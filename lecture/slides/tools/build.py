#!/usr/bin/env python3
"""由 src/ 里的幻灯片源文件重新生成 PDF、PPTX 和讲稿备注。

用法（在 lecture/slides/ 下）:
    python3 tools/build.py                      # 字体从 Google Fonts 联网加载
    python3 tools/build.py --fonts-dir DIR      # 用 DIR/@fontsource/... 里的本地字体
    python3 tools/build.py --only pdf           # 只出 PDF；--only pptx 只出 PPTX

依赖: Python 的 playwright（含 Chromium）与 pypdf；PPTX 另需 Node.js 和 pptxgenjs。
"""
import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
SRC = ROOT / "src"
BUILD = ROOT / "build"

TITLE = "水滴的表面为什么是光滑的"
# 分阶段文件: (文件名, 讲稿里的称呼, deck.json 里的 section, 额外页)
PARTS = [
    ("0-开场与结尾", "开场与结尾", "intro", ["closing", "thanks"]),
    ("1-朝向", "阶段 1　朝向", "stage1", []),
    ("2-多少", "阶段 2　多少", "stage2", []),
    ("3-位置", "阶段 3　位置", "stage3", []),
    ("4-斜率", "阶段 4　斜率", "stage4", []),
    ("5-切平面", "阶段 5　切平面", "stage5", []),
    ("6-附录", "附录　完整证明", "appendix", []),
]
TAIL = ["closing", "thanks"]  # 结尾两页不属于任何一个阶段

# 幻灯片查看器自带的默认样式: 1920x1080 画布, 标题和段落无外边距
BASE_CSS = """
@page{size:1920px 1080px;margin:0}
html,body{margin:0;padding:0}
body{counter-reset:page}
section{display:block;position:relative;box-sizing:border-box;width:1920px;height:1080px;overflow:hidden;break-after:page}
h1,h2,h3,p{margin:0}
h1{font-size:96px;font-weight:600}h2{font-size:64px;font-weight:600}h3{font-size:44px;font-weight:600}
p{font-size:32px;font-weight:400}
aside{display:none}
"""

# PPTX 里用各人电脑上都有的字体, 所以量尺寸时换成度量相同或相近的字体
PPT_FONTS = [
    ("'STIX Two Text'", "'Times New Roman','Liberation Serif'"),
    ("'Noto Sans SC'", "'Microsoft YaHei','Noto Sans CJK SC','Noto Sans SC'"),
]

EXTRACT_JS = r"""
(sec) => {
  const R = sec.getBoundingClientRect();
  const rel = (r) => ({x: r.left - R.left, y: r.top - R.top, w: r.width, h: r.height});
  const px = (v) => parseFloat(v) || 0;
  const fam = (f) => f.split(',')[0].trim().replace(/^['"]|['"]$/g, '');
  const res = {id: sec.id, bg: getComputedStyle(sec).backgroundColor, notes: '', items: [], texts: [], foot: [], pg: null};
  const aside = sec.querySelector('aside');
  if (aside) res.notes = aside.textContent.replace(/[ \t\r\n]+/g, ' ').trim();
  const hosts = new Set();
  sec.querySelectorAll('svg').forEach((s) => hosts.add(s.parentElement));
  const runsOf = (block) => {
    const out = [];
    const walk = (node, st) => {
      for (const ch of node.childNodes) {
        if (ch.nodeType === 3) {
          const t = ch.nodeValue.replace(/[ \t\r\n]+/g, ' ');
          if (t) out.push(Object.assign({t}, st));
        } else if (ch.nodeType === 1) {
          if (ch.tagName === 'BR') { out.push({br: true}); continue; }
          const cs = getComputedStyle(ch);
          walk(ch, {b: parseInt(cs.fontWeight) >= 600, i: cs.fontStyle === 'italic', color: cs.color,
                    sub: st.sub || ch.tagName === 'SUB', sup: st.sup || ch.tagName === 'SUP'});
        }
      }
    };
    const cs = getComputedStyle(block);
    walk(block, {b: parseInt(cs.fontWeight) >= 600, i: cs.fontStyle === 'italic', color: cs.color, sub: false, sup: false});
    const lines = [[]];
    for (const r of out) { if (r.br) lines.push([]); else lines[lines.length - 1].push(r); }
    for (const line of lines) {
      let prevSpace = true;
      for (const r of line) {
        if (prevSpace) r.t = r.t.replace(/^ /, '');
        if (r.t) prevSpace = r.t.endsWith(' ');
      }
      for (let k = line.length - 1; k >= 0; k--) {
        line[k].t = line[k].t.replace(/ $/, '');
        if (line[k].t) break;
      }
    }
    return lines.map((l) => l.filter((r) => r.t));
  };
  let n = 0;
  for (const el of sec.querySelectorAll('*')) {
    if (el.closest('aside') || el.closest('svg')) continue;
    const cs = getComputedStyle(el), tag = el.tagName, rect = rel(el.getBoundingClientRect());
    if (hosts.has(el)) {
      const name = sec.id + '-' + (++n);
      el.setAttribute('data-host', name);
      const svg = el.querySelector('svg');
      res.items.push({kind: 'img', name, rect, alt: (svg && svg.getAttribute('aria-label')) || ''});
      continue;
    }
    if (tag === 'DIV') {
      const painted = cs.backgroundColor !== 'rgba(0, 0, 0, 0)', bt = px(cs.borderTopWidth);
      if (painted || bt > 0) {
        res.items.push({kind: 'box', rect, cls: el.className, fill: painted ? cs.backgroundColor : null,
                        radius: px(cs.borderTopLeftRadius), top: bt > 0 ? {w: bt, color: cs.borderTopColor} : null});
      }
      continue;
    }
    if (/^(H1|H2|H3|P)$/.test(tag)) {
      const range = document.createRange();
      range.selectNodeContents(el);
      // 文字框只取内容区：带底色的“药丸”把内边距留给图片里的底色
      const pad = [px(cs.paddingTop), px(cs.paddingRight), px(cs.paddingBottom), px(cs.paddingLeft)];
      rect.x += pad[3]; rect.y += pad[0]; rect.w -= pad[1] + pad[3]; rect.h -= pad[0] + pad[2];
      const t = {tag, cls: el.className, rect, tw: range.getBoundingClientRect().width, size: px(cs.fontSize), lh: px(cs.lineHeight) || px(cs.fontSize) * 1.2,
                 color: cs.color, align: cs.textAlign, nowrap: cs.whiteSpace === 'nowrap', ls: px(cs.letterSpacing),
                 fam: fam(cs.fontFamily), bold: parseInt(cs.fontWeight) >= 600, lines: runsOf(el)};
      if (el.closest('.foot')) res.foot.push(t); else res.texts.push(t);
    }
  }
  const pg = sec.querySelector('.pg, .pgw');
  if (pg) { const cs = getComputedStyle(pg, '::after'); res.pg = {rect: rel(pg.getBoundingClientRect()), color: cs.color, size: px(cs.fontSize)}; }
  return res;
}
"""


def load_deck():
    deck = json.loads((SRC / "deck.json").read_text(encoding="utf-8"))
    order = deck["order"]
    starts = {name: order.index(sec["start"]) for name, sec in deck["sections"].items()}
    bounds = sorted(starts.values()) + [len(order)]
    spans = {}
    for name, start in starts.items():
        end = bounds[bounds.index(start) + 1]
        spans[name] = [s for s in order[start:end] if s not in TAIL]
    parts = [{"file": f, "label": label, "slides": spans[sec] + extra} for f, label, sec, extra in PARTS]
    return deck, order, parts


def font_links(deck, fonts_dir):
    if not fonts_dir:
        return "".join('<link rel="stylesheet" href="%s">' % f["href"] for f in deck["faces"].values())
    base = pathlib.Path(fonts_dir).resolve() / "@fontsource"
    files = [("noto-sans-sc", ["400", "700", "900"]), ("stix-two-text", ["400", "400-italic", "600", "600-italic"]),
             ("noto-sans-math", ["400"])]
    out = ""
    for pkg, names in files:
        for name in names:
            css = base / pkg / (name + ".css")
            if not css.exists():
                sys.exit("找不到字体文件 %s（先在该目录下 npm install @fontsource/%s）" % (css, pkg))
            out += '<link rel="stylesheet" href="%s">' % css.as_uri()
    return out


def page_html(deck, order, links, css):
    body = "\n".join((SRC / "slides" / (sid + ".html")).read_text(encoding="utf-8") for sid in order)
    return ('<!DOCTYPE html><html lang="zh-Hans"><head><meta charset="utf-8"><title>%s</title>%s<style>%s\n%s</style></head>'
            "<body>\n%s\n</body></html>" % (deck["title"], links, BASE_CSS, css, body))


def open_page(browser, path, scale=1):
    page = browser.new_page(viewport={"width": 1920, "height": 1080}, device_scale_factor=scale)
    page.goto(path.as_uri())
    page.evaluate("() => document.fonts.ready")
    page.wait_for_timeout(1500)
    return page


def build_pdf(browser, deck, order, parts, fonts_dir):
    from pypdf import PdfReader, PdfWriter

    css = (SRC / "deck.css").read_text(encoding="utf-8")
    html = BUILD / "print.html"
    html.write_text(page_html(deck, order, font_links(deck, fonts_dir), css), encoding="utf-8")
    page = open_page(browser, html)
    full = ROOT / (TITLE + ".pdf")
    page.pdf(path=str(full), width="1920px", height="1080px", print_background=True, prefer_css_page_size=True)
    page.close()
    reader = PdfReader(str(full))
    if len(reader.pages) != len(order):
        sys.exit("PDF 有 %d 页, 幻灯片有 %d 张: 有一页的内容溢出了" % (len(reader.pages), len(order)))
    (ROOT / "分阶段").mkdir(exist_ok=True)
    for part in parts:
        writer = PdfWriter()
        for sid in part["slides"]:
            writer.add_page(reader.pages[order.index(sid)])
        writer.add_metadata({"/Title": "%s：%s" % (TITLE, part["label"])})
        with open(ROOT / "分阶段" / (part["file"] + ".pdf"), "wb") as f:
            writer.write(f)
    print("PDF: %d 页, 分阶段 %d 份" % (len(order), len(parts)))


def build_pptx(browser, deck, order, parts):
    css = (SRC / "deck.css").read_text(encoding="utf-8")
    for old, new in PPT_FONTS:
        css = css.replace(old, new)
    html = BUILD / "measure.html"
    html.write_text(page_html(deck, order, "", css), encoding="utf-8")
    img = BUILD / "img"
    shutil.rmtree(img, ignore_errors=True)
    img.mkdir(parents=True)
    page = open_page(browser, html, scale=2)
    slides = [page.evaluate(EXTRACT_JS, page.query_selector("section#" + sid)) for sid in order]
    # 图里的文字另作可编辑的文本框, 截图时先隐去
    page.add_style_tag(content="section *{color:transparent !important}.pg::after,.pgw::after{color:transparent !important}")
    for slide in slides:
        for item in slide["items"]:
            if item["kind"] == "img":
                page.locator('[data-host="%s"]' % item["name"]).screenshot(path=str(img / (item["name"] + ".png")))
    page.close()
    data = {"title": TITLE, "full": deck["title"], "order": order, "slides": slides, "parts": parts,
            "sections": [{"label": p["label"], "slides": p["slides"]} for p in parts]}
    (BUILD / "pptx.json").write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
    subprocess.run(["node", str(HERE / "build_pptx.js"), str(BUILD / "pptx.json"), str(ROOT)], check=True)


def build_notes(order, parts):
    out = ["# 讲稿备注", "", "每页幻灯片的备注，按阶段排列。PPTX 里同样的文字在各页的备注栏。", ""]
    seen = [p for p in parts if p["file"] != PARTS[0][0]]
    intro = parts[0]
    groups = [("开场", [s for s in intro["slides"] if s not in TAIL])] + [(p["label"], p["slides"]) for p in seen[:-1]] + [("结尾", TAIL)] + [(p["label"], p["slides"]) for p in seen[-1:]]
    for label, ids in groups:
        out += ["## " + label, ""]
        for sid in ids:
            text = (SRC / "slides" / (sid + ".html")).read_text(encoding="utf-8")
            head = re.search(r"<h[12]>(.*?)</h[12]>", text, re.S)
            title = re.sub(r"<[^>]+>", "", head.group(1)) if head else sid
            note = re.search(r"<aside>(.*?)</aside>", text, re.S)
            body = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", note.group(1))).strip() if note else ""
            out += ["**第 %d 页　%s**" % (order.index(sid) + 1, title), "", body or "（无备注）", ""]
    (ROOT / "讲稿备注.md").write_text("\n".join(out), encoding="utf-8")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--fonts-dir", help="含 @fontsource/noto-sans-sc 等字体包的 node_modules 目录")
    ap.add_argument("--only", choices=["pdf", "pptx", "notes"], help="只生成其中一种")
    args = ap.parse_args()
    from playwright.sync_api import sync_playwright

    BUILD.mkdir(exist_ok=True)
    deck, order, parts = load_deck()
    if args.only in (None, "notes"):
        build_notes(order, parts)
    if args.only == "notes":
        return
    with sync_playwright() as pw:
        browser = pw.chromium.launch()
        if args.only in (None, "pdf"):
            build_pdf(browser, deck, order, parts, args.fonts_dir)
        if args.only in (None, "pptx"):
            build_pptx(browser, deck, order, parts)
        browser.close()


if __name__ == "__main__":
    main()
