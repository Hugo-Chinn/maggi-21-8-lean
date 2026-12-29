// 把 build.py 量好的版面写成可编辑的 PPTX：整套一份，分阶段各一份。
//   node tools/build_pptx.js build/pptx.json <输出目录>
// 文字是文本框，底色块是形状，图是图片（图上的标注仍是文本框）。标题在版式的标题占位符里，
// 页脚和页码在版式上：改“主讲 [姓名]”请到“视图 → 幻灯片母版”里对应的版式改一次。
const fs = require("fs");
const path = require("path");
const pptxgen = require("pptxgenjs");
const JSZip = require(require.resolve("jszip", { paths: [require.resolve("pptxgenjs")] }));

const [, , jsonPath, outDir] = process.argv;
if (!jsonPath || !outDir) {
	console.error("用法: node build_pptx.js build/pptx.json <输出目录>");
	process.exit(2);
}
const D = JSON.parse(fs.readFileSync(jsonPath, "utf8"));
const IMG = path.join(path.dirname(jsonPath), "img");
const IN = 144; // 1920 px = 13.333 in
const PT = 0.5; // 1 px = 0.5 pt

// 主题：各人电脑上都有的字体；颜色就是幻灯片的配色
const THEME = {
	name: "水滴",
	headFontFace: "Microsoft YaHei",
	bodyFontFace: "Times New Roman",
	eastAsian: "Microsoft YaHei",
	colors: {
		dk1: "18202B", lt1: "F5F1E8", dk2: "17365D", lt2: "EBE5D8",
		accent1: "C5341F", accent2: "1E4A80", accent3: "4A5462", accent4: "C9D6E8", accent5: "DCE6F2", accent6: "7A8390",
		hlink: "1E4A80", folHlink: "4A5462",
	},
};
const SCHEME = { dk1: "tx1", lt1: "bg1", dk2: "tx2", lt2: "bg2" };
const BY_HEX = {};
for (const [slot, hex] of Object.entries(THEME.colors)) if (!(hex in BY_HEX)) BY_HEX[hex] = SCHEME[slot] || slot;
BY_HEX[THEME.colors.hlink] = "accent2";
BY_HEX[THEME.colors.folHlink] = "accent3";

const hex = (rgb) => {
	const m = rgb.match(/[\d.]+/g).map(Number);
	return m.slice(0, 3).map((v) => Math.round(v).toString(16).padStart(2, "0")).join("").toUpperCase();
};
const col = (rgb) => BY_HEX[hex(rgb)] || hex(rgb);
const plain = (t) => t.lines.map((l) => l.map((r) => r.t).join("")).join(" ");
const isSans = (t) => /YaHei|Noto Sans/.test(t.fam);
const isTitle = (t) => t.tag === "H1" || t.tag === "H2";

// 数学符号单独指定字体，免得 PowerPoint 拿中文字体里的全角符号来顶替
const IN_TIMES = new Set([0x2202, 0x2206, 0x220f, 0x2211, 0x2212, 0x2215, 0x2219, 0x221a, 0x221e, 0x2229, 0x222b, 0x2248, 0x2260, 0x2261, 0x2264, 0x2265, 0x2190, 0x2191, 0x2192, 0x2193, 0x2194, 0x2195]);
const RANGES = [[0x2016, 0x2016], [0x2100, 0x214f], [0x2190, 0x23ff], [0x25a0, 0x25ff], [0x27c0, 0x27ff], [0x2900, 0x2bff]];
const isMath = (ch) => {
	const c = ch.codePointAt(0);
	return !IN_TIMES.has(c) && RANGES.some(([a, b]) => c >= a && c <= b);
};
function splitMath(text) {
	const out = [];
	for (const ch of text) {
		const math = isMath(ch);
		if (out.length && out[out.length - 1].math === math) out[out.length - 1].t += ch;
		else out.push({ t: ch, math });
	}
	return out;
}

function runs(t) {
	const out = [];
	t.lines.forEach((line, li) => {
		const pieces = [];
		for (const r of line) for (const p of splitMath(r.t)) pieces.push({ ...r, t: p.t, math: p.math });
		if (!pieces.length) pieces.push({ t: "", color: t.color });
		pieces.forEach((r, k) => {
			const o = {};
			if (r.b && !t.bold) o.bold = true;
			if (r.i) o.italic = true;
			if (r.color !== t.color) o.color = col(r.color);
			if (r.sub) o.subscript = true;
			if (r.sup) o.superscript = true;
			if (r.math) o.fontFace = "Cambria Math";
			if (li > 0 && k === 0) o.softBreakBefore = true;
			out.push({ text: r.t, options: o });
		});
	});
	return out;
}

function textOpts(t, name) {
	// 单行且框和字一样宽的（页脚、图上的标注）不折行，免得换了字体多出一行
	const oneLine = t.nowrap || (t.rect.h < 1.5 * t.lh && t.rect.w - t.tw < 24);
	const slack = oneLine ? Math.max(48, t.rect.w * 0.15) : 24;
	const o = {
		x: t.rect.x / IN, y: t.rect.y / IN, w: (t.rect.w + slack) / IN, h: t.rect.h / IN,
		margin: 0, valign: "top", align: t.align === "center" ? "center" : /right|end/.test(t.align) ? "right" : "left",
		fontSize: t.size * PT, color: col(t.color), bold: t.bold, wrap: !oneLine, fit: "none",
		lineSpacing: t.lh * PT, isTextBox: true, objectName: name,
	};
	if (o.align === "center") o.x -= slack / 2 / IN; // 居中的字：余量两边各放一半
	if (o.align === "right") o.x -= slack / IN; // 靠右的字：余量放在左边
	if (isSans(t)) o.fontFace = "+mj-lt";
	if (t.ls) o.charSpacing = t.ls * PT;
	return o;
}

// 版式：同样的底色、标题位置和页脚的幻灯片共用一个
function layoutKey(s) {
	const title = s.texts.find(isTitle);
	return [s.bg, title ? [title.tag, Math.round(title.rect.x), Math.round(title.rect.y), title.size].join(",") : "-", s.foot.map(plain).join("|")].join("#");
}
const overlaps = (a, b) => a.x < b.x + b.w && b.x < a.x + a.w && a.y < b.y + b.h && b.y < a.y + a.h;
const footCovered = (s) => s.foot.some((f) => s.items.some((it) => overlaps(f.rect, it.rect)));
function layoutName(s) {
	if (s.foot.length) return s.foot.map(plain).join("｜");
	return s.id === "cover" ? "封面" : "大标题";
}

function defineLayouts(pres, slides, all) {
	const names = {};
	for (const s of slides) {
		const key = layoutKey(s);
		if (names[key]) continue;
		const name = layoutName(s);
		names[key] = name;
		const peers = all.filter((p) => layoutKey(p) === key);
		const title = s.texts.find(isTitle);
		const objects = [];
		if (title) {
			objects.push({ placeholder: { options: {
				name: "title", type: "title", x: title.rect.x / IN, y: title.rect.y / IN, w: (1920 - 2 * title.rect.x) / IN, h: title.rect.h / IN,
				fontSize: title.size * PT, bold: true, color: col(title.color), align: "left", valign: "top", margin: 0,
			}, text: "" } });
		}
		const covered = peers.some(footCovered);
		(covered ? [] : s.foot).forEach((f, k) => {
			const o = textOpts(f, "页脚 " + (k + 1));
			if (k > 0) { // 右边的页脚靠右对齐，停在两位数页码的左边
				const right = Math.min(...peers.map((p) => p.foot[k].rect.x + p.foot[k].rect.w));
				o.x = (right - 600) / IN; o.w = 600 / IN; o.align = "right";
			}
			delete o.isTextBox; delete o.objectName;
			objects.push({ text: { text: plain(f), options: o } });
		});
		const def = { title: name, background: { color: col(s.bg) }, objects };
		if (s.pg) {
			def.slideNumber = {
				x: (s.pg.rect.x + s.pg.rect.w - 96) / IN, y: s.pg.rect.y / IN, w: 96 / IN, h: s.pg.rect.h / IN,
				fontFace: "+mj-lt", fontSize: s.pg.size * PT, color: col(s.pg.color), bold: true, align: "right", margin: 0,
			};
		}
		pres.defineSlideMaster(def);
	}
	return (s) => names[layoutKey(s)];
}

async function finish(file, firstSlideNum) {
	const zip = await JSZip.loadAsync(fs.readFileSync(file));
	const themePart = "ppt/theme/theme1.xml";
	const slots = ["dk1", "lt1", "dk2", "lt2", "accent1", "accent2", "accent3", "accent4", "accent5", "accent6", "hlink", "folHlink"];
	const scheme = `<a:clrScheme name="${THEME.name}">` + slots.map((k) => `<a:${k}><a:srgbClr val="${THEME.colors[k]}"/></a:${k}>`).join("") + "</a:clrScheme>";
	let theme = await zip.file(themePart).async("string");
	theme = theme
		.replace(/<a:clrScheme\b[\s\S]*?<\/a:clrScheme>/, () => scheme)
		.replace(/(<a:(?:theme|fontScheme)\b[^>]*?\bname=")[^"]*"/g, (_, head) => `${head}${THEME.name}"`)
		.replace(/<a:ea typeface=""\/>/g, `<a:ea typeface="${THEME.eastAsian}"/>`);
	if (!theme.includes(scheme)) throw new Error("主题里没有找到配色方案");
	zip.file(themePart, theme);
	if (firstSlideNum > 1) {
		const part = "ppt/presentation.xml";
		const xml = await zip.file(part).async("string");
		zip.file(part, xml.replace(/<p:presentation\b/, `<p:presentation firstSlideNum="${firstSlideNum}"`));
	}
	for (const name of Object.keys(zip.files)) {
		if (zip.files[name].dir) { delete zip.files[name]; continue; }
		if (!name.endsWith(".xml")) continue;
		const xml = await zip.file(name).async("string");
		const bad = xml.match(/<a:srgbClr val="((?![0-9A-Fa-f]{6}")[^"]*)"/);
		if (bad) throw new Error(`${name} 里有不是六位十六进制的颜色 ${bad[1]}`);
		// 标题字体的引用：中文和复杂文种各用主题里自己的那一项
		const fixed = xml.replace(/(<a:(ea|cs) typeface=")\+mj-lt"/g, (_, head, slot) => `${head}+mj-${slot}"`);
		if (fixed !== xml) zip.file(name, fixed);
	}
	fs.writeFileSync(file, await zip.generateAsync({ type: "nodebuffer", compression: "DEFLATE" }));
}

async function build(file, ids, title) {
	const byId = Object.fromEntries(D.slides.map((s) => [s.id, s]));
	const slides = ids.map((id) => byId[id]);
	const pres = new pptxgen();
	pres.layout = "LAYOUT_WIDE";
	pres.title = title;
	pres.theme = { headFontFace: THEME.headFontFace, bodyFontFace: THEME.bodyFontFace };
	const layoutOf = defineLayouts(pres, slides, D.slides);
	const sectionOf = (id) => D.sections.find((sec) => sec.slides.includes(id)).label;
	const tail = ["closing", "thanks"];
	const label = (id) => (tail.includes(id) ? "结尾" : sectionOf(id) === D.sections[0].label ? "开场" : sectionOf(id));
	const seen = new Set();
	for (const s of slides) {
		const section = label(s.id);
		if (!seen.has(section)) { pres.addSection({ title: section }); seen.add(section); }
		const slide = pres.addSlide({ masterName: layoutOf(s), sectionTitle: section });
		let n = 0;
		for (const it of s.items) {
			const box = { x: it.rect.x / IN, y: it.rect.y / IN, w: it.rect.w / IN, h: it.rect.h / IN };
			if (it.kind === "img") {
				slide.addImage({ path: path.join(IMG, it.name + ".png"), ...box, altText: it.alt, objectName: "图 " + ++n });
				continue;
			}
			if (it.fill) {
				const shape = it.radius > 0 ? pres.ShapeType.roundRect : pres.ShapeType.rect;
				const opt = { ...box, fill: { color: col(it.fill) }, objectName: "底色块 " + ++n };
				if (it.radius > 0) opt.rectRadius = it.radius / IN;
				slide.addShape(shape, opt);
			}
			if (it.top) slide.addShape(pres.ShapeType.rect, { ...box, h: it.top.w / IN, fill: { color: col(it.top.color) }, objectName: "水面线 " + ++n });
		}
		let k = 0;
		for (const t of s.texts) {
			if (isTitle(t) && t === s.texts.find(isTitle)) slide.addText(runs(t), { placeholder: "title" });
			else slide.addText(runs(t), textOpts(t, "文字 " + ++k));
		}
		if (footCovered(s)) s.foot.forEach((f, i) => slide.addText(runs(f), textOpts(f, "页脚 " + (i + 1))));
		if (s.notes) slide.addNotes(s.notes);
	}
	fs.mkdirSync(path.dirname(file), { recursive: true });
	await pres.writeFile({ fileName: file });
	await finish(file, D.order.indexOf(ids[0]) + 1);
}

(async () => {
	await build(path.join(outDir, D.title + ".pptx"), D.order, D.full);
	for (const part of D.parts) await build(path.join(outDir, "分阶段", part.file + ".pptx"), part.slides, `${D.title}：${part.label}`);
	console.log(`PPTX: 整套 ${D.order.length} 页, 分阶段 ${D.parts.length} 份`);
})().catch((e) => { console.error(e.message); process.exit(1); });
