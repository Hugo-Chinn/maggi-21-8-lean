# 报告幻灯片

讨论班报告用的幻灯片，共 44 页。主线是“对水面看得越来越细”：朝向 → 多少 → 位置 → 斜率 → 切平面，五个阶段各由一位同学讲。

## 文件

| 文件 | 内容 |
|---|---|
| [水滴的表面为什么是光滑的.pdf](水滴的表面为什么是光滑的.pdf) | 整套，在 GitHub 上可以直接翻看 |
| [水滴的表面为什么是光滑的.pptx](水滴的表面为什么是光滑的.pptx) | 整套，可编辑 |
| [分阶段/](分阶段/) | 每个阶段单独一份，PDF 和 PPTX 各一 |
| [讲稿备注.md](讲稿备注.md) | 每一页的讲稿（PPTX 里在各页的备注栏） |
| [src/](src/) | 幻灯片源文件：每页一个 HTML，样式在 `deck.css`，顺序在 `deck.json` |
| [tools/](tools/) | 由源文件生成 PDF、PPTX 和讲稿备注的脚本 |

## 分阶段的文件

| 文件 | 页码 | 讲稿段号 | 时长 | 主讲 |
|---|---|---|---|---|
| `分阶段/0-开场与结尾` | 1–3、43–44 | — | — | 胡国庆 |
| `分阶段/1-朝向` | 4–14 | 01–04 | 约 19 分钟 | 胡国庆 |
| `分阶段/2-多少` | 15–21 | 05–07、附录 J | 约 14 分钟 | 吴骏 |
| `分阶段/3-位置` | 22–28 | 08–10 | 约 13 分钟 | 刘嵩 |
| `分阶段/4-斜率` | 29–35 | 11–15 | 约 22 分钟 | 王冠军 |
| `分阶段/5-切平面` | 36–42 | 16–20 | 约 19 分钟 | 张书翌 |

页码接着整套的顺序编，比如 `2-多少` 从第 15 页起。阶段 2 按证明的逻辑顺序讲：07 → 附录 J → 05 → 06。

## 各人改自己的那一份

直接改 `分阶段/` 里自己那份 PPTX，各人只动自己的文件，提交时不会互相冲突。

- **文字**都是文本框，可以直接改。每页的讲稿在备注栏。
- **图**是图片；图上的字母和标注是压在图片上面的文本框，可以单独挪动和修改。要换图就替换图片。
- **页脚**里的“主讲 某某”和页码放在版式上：打开“视图 → 幻灯片母版”，找到本阶段的版式，改一次整段生效。
- **页码起始值**在“设计 → 幻灯片大小 → 自定义幻灯片大小 → 幻灯片编号起始值”。
- **字体**：PPTX 用 Times New Roman、微软雅黑和 Cambria Math，都是 Office 自带的。PDF 用 STIX Two Text 和思源黑体，字形与 PPTX 略有差别。

定稿后合成整套：在 PowerPoint 里把各阶段的页按顺序拷进整套文件，再另存一份 PDF。

**注意**　PPTX 是由 `src/` 转换出来的，在 PPTX 里的改动不会回到 `src/` 和 PDF。重跑 `tools/build.py` 会用 `src/` 的内容覆盖这里所有的 PDF 和 PPTX，手工改过的 PPTX 请先另存。源文件更新后，仓库里只重新提交内容有变化的那几份，其余阶段的 PPTX 不会被覆盖。

## 从源文件重新生成

需要 Python 3、Node.js 和能联网下载字体的环境。在本目录下：

```bash
pip install playwright pypdf
playwright install chromium
npm install pptxgenjs
python3 tools/build.py
```

- 只出一种：`python3 tools/build.py --only pdf`（或 `pptx`、`notes`）。
- 离线生成 PDF：先 `npm install @fontsource/noto-sans-sc @fontsource/stix-two-text @fontsource/noto-sans-math`，再加参数 `--fonts-dir node_modules`。
- 中间文件写在 `build/`，不入库。

## 核对情况

- 幻灯片的内容对应[讲稿](../水滴与正则性.pdf)第 01–19 段和附录 A–L。它和讲稿一样属于文字推导与直觉解释，**没有经过 Lean 检查**；Lean 检查的范围见仓库首页的“验证边界”。
- PDF 已逐页看过版面。
- PPTX 通过了文件结构校验，并用 LibreOffice 渲染后逐页看过；没有在 PowerPoint 或 WPS 里实际打开过，个别行的位置可能有几个像素的出入。分阶段文件的页码起始值 LibreOffice 不认，在 PowerPoint 里才生效。

PDF 内嵌了 Noto Sans SC、STIX Two Text、Noto Sans Math 三种字体的子集，它们按 SIL Open Font License 1.1 发布。
