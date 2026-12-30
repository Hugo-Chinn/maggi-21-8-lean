# 水滴的边界为什么会变平？

Maggi 定理 21.8（周长几乎极小集的约化边界正则性）的 Lean 4 形式化证明，附中文讨论班讲稿、补讲、离线导读和研究笔记。

> Francesco Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University Press, 2012, Theorem 21.8, p. 282.

## 下载

- **[一键下载全部材料（ZIP）](https://github.com/Hugo-Chinn/maggi-21-8-lean/archive/refs/heads/main.zip)**
- [只下载 38 页讲稿 PDF](https://github.com/Hugo-Chinn/maggi-21-8-lean/raw/main/lecture/%E6%B0%B4%E6%BB%B4%E4%B8%8E%E6%AD%A3%E5%88%99%E6%80%A7.pdf)
- [只下载一页上台速查 PDF](https://github.com/Hugo-Chinn/maggi-21-8-lean/raw/main/lecture/%E4%B8%8A%E5%8F%B0%E9%80%9F%E6%9F%A5.pdf)
- [只下载 84 页报告幻灯片 PDF](https://github.com/Hugo-Chinn/maggi-21-8-lean/raw/main/lecture/slides/%E6%B0%B4%E6%BB%B4%E7%9A%84%E8%A1%A8%E9%9D%A2%E4%B8%BA%E4%BB%80%E4%B9%88%E6%98%AF%E5%85%89%E6%BB%91%E7%9A%84.pdf)（[可编辑 PPTX](https://github.com/Hugo-Chinn/maggi-21-8-lean/raw/main/lecture/slides/%E6%B0%B4%E6%BB%B4%E7%9A%84%E8%A1%A8%E9%9D%A2%E4%B8%BA%E4%BB%80%E4%B9%88%E6%98%AF%E5%85%89%E6%BB%91%E7%9A%84.pptx)，[分阶段版本](lecture/slides/分阶段/)）

**离线导读**　下载 ZIP 并解压，用浏览器打开 `lecture/证明导读.html`。它不需要联网。请让它和上面两份 PDF 留在同一文件夹，页内链接才能跳转。在 GitHub 网页上点开 HTML 只会看到源码。

## 从哪里读起

| 顺序 | 内容 | 说明 |
|---|---|---|
| 1 | [中文讲稿](lecture/水滴与正则性.pdf)（[Typst 源](lecture/水滴与正则性.typ)） | 90 分钟版本。先看第 5 页的条件与结论。第 3–22 页讲解，第 23 页问答，第 24–36 页是证明附录。页码比正文段号大 2。 |
| 2 | [阅读说明](lecture/阅读说明.md) | 建议的阅读顺序与复编方法。 |
| 3 | [初读报告](lecture/初读报告.md) 与 [补讲](lecture/补讲.md) | 初读报告记录 Claude 模拟初学者逐页阅读的结果。补讲展开第 13–17 页，并补上第 10 页闭包点处的体积下界、订正第 34 页笔误。讲稿 PDF 本身未改版，备课时请对照补讲。 |
| 4 | [有限尺度主证明的 Lean 入口](Maggi/Global218.lean) | 定理 `Maggi.Water.theorem21_8_global`。配合[形式化说明](FORMALIZATION.md)和[实际依赖路径](tests/Lean路径.md)阅读。 |
| 5 | [上台速查](lecture/上台速查.pdf) | 一页纸，演讲时带上台。 |
| 6 | [离线导读](lecture/证明导读.html) | 可拖动的图示，说明一次“平坦性改善”。下载后打开。 |
| 7 | [报告幻灯片](lecture/slides/) | 84 页（正文 46 页，附录 38 页），按“朝向、多少、位置、斜率、切平面”分五个阶段。有整套和分阶段的 PDF、可编辑 PPTX，以及每页的讲稿备注。用法见[说明](lecture/slides/README.md)。 |

## 主定理说了什么

**假设**见 [SupMinimizer](Maggi/SupPerimeter.lean#L359-L371) 与主定理的两个维数条件。

- 环境空间是有限维实内积空间，维数 `m + 1`，且 `m ≥ 1`。体积取加法 Haar 测度。
- `A` 是开集，`F` 可测。`F` 在 `A` 的每个紧子集上周长有限。周长定义为光滑紧支撑测试场散度积分的上确界。
- `Λ ≥ 0`，`0 < r₀`，`Λ r₀ ≤ 1`。
- **标准边界代表**　`A` 中的点属于 `∂F`，当且仅当每个以它为心、闭包包含于 `A` 的正半径开球 `B` 都满足 `P(F; B) ≠ 0`。
- **几乎极小性**　对 `0 < r < r₀`、闭球含于 `A`、且 `F △ G` 的闭包含于开球 `B` 的可测竞争集 `G`，有 `P(F; B) ≤ P(G; B) + Λ |F △ G|`。

**结论**

1. `A` 内的约化边界包含于拓扑边界。
2. 对每个 `0 < γ < 1/2`，每个约化点附近的边界是 `C^{1,γ}` 图像。
3. 约化边界在 `A ∩ ∂F` 中相对开。
4. 其余部分的 `m` 维 Hausdorff 测度为零。

定理允许存在奇异点。把它用到真实水滴时，固定体积需要另行构造体积补偿，接触线不在范围内。

## 验证边界

Lean 已检查 `theorem21_8_global` 及其依赖。记录中的公理依赖只有 `propext`、`Classical.choice`、`Quot.sound`，Lean 源码中没有 `sorry`。作者机器上的一次检查记录见 [build.log](build.log)，请以你本地 `./check.sh` 的结果为准。

**还需单独核对的内容**

- 讲稿、补讲、离线导读和研究笔记中的文字推导与直觉解释。
- 薄膜、压力、调和极限等模型类比。
- 形式化命题与原书陈述是否对应，这需要读者对照定义自行判断。
- 原书第 353 页未取得，本项目不主张逐页复原原书证明。

公理检查只说明证明项没有使用额外公理，不会消去定理的显式假设。讲稿与 Lean 有三处路线不同，见讲稿第 37 页。

## 各条证明路线

只有第一条是上面所说的完整形式化结果。

| 路线 | 位置 | 依靠什么 | Lean 状态 |
|---|---|---|---|
| **有限尺度径向核估计（主证明）** | `Maggi/`。中文版见讲稿 | 标准实分析、测度论、线性代数与泛函分析 | 主定理已形式化 |
| 原书路线整理 | [Theorem-21.8.pdf](notes/Theorem-21.8.pdf) | 引用原书命题 22.3、定理 26.3 与密度估计 | 未形式化 |
| 两种证明 | [Two-proofs.pdf](notes/Two-proofs.pdf) | 其一引用 Schmidt–Schütt 的定理。其二按原书柱形 excess 迭代，引用密度估计与引理 26.4 | 未形式化 |
| De Giorgi + Allard | [Proof.pdf](notes/Proof.pdf) | 引用两个大定理。结论强于 21.8 | 未形式化 |
| 平均值与调和极限 | [Waterdrop-proof.md](notes/Waterdrop-proof.md) | 独立的数学笔记 | 未经 Lean 核验 |
| 旧版柱形 excess | [EXCESS.md](EXCESS.md) | **条件定理**，另需 `Cuts`、`Improvement`、`Sheets` 三项输入 | 条件版本已检查。主路线用 [Glue.cuts](Maggi/Glue.lean) 构造 Cuts，后两项由薄层改善与图像论证替代 |

[WATERDROP.md](WATERDROP.md) 是早期的 90 分钟路线说明，时间安排和记号以定稿讲稿为准。笔记引用的论文和书籍没有随仓库分发，请按文中链接查阅。

## 复现

先安装 [elan](https://github.com/leanprover/elan)，再在终端运行以下命令。

```bash
git clone https://github.com/Hugo-Chinn/maggi-21-8-lean.git
cd maggi-21-8-lean
lake exe cache get
./check.sh
```

- 工具链固定为 **Lean 4.19.0**（见 `lean-toolchain`）和 Mathlib v4.19.0，elan 会自动选用。
- 首次获取依赖需要联网。
- `check.sh` 逐模块从源码编译，警告按错误处理，并运行公理审计、半空间非空性检验和附加测试。看到末尾的 `PASS` 行即通过。
- 这是 bash 脚本，Windows 建议在 WSL 中运行。从 ZIP 解压后若提示没有执行权限，用 `bash check.sh`。

## 目录

```text
Maggi/            Lean 模块。主入口 Global218.lean
Maggi.lean        抽象的迭代与图像引理（主证明和旧版路线都用到）
Audit.lean        主定理类型与公理依赖审计
tests/            附加检验与声明依赖路径
lecture/          讲稿、速查、补讲、初读报告、离线导读、插图
lecture/slides/   报告幻灯片：PDF、PPTX、分阶段版本、源文件与生成脚本
notes/            研究笔记（其他证明路线）
check.sh          一键全量检查
```

## 参与

欢迎 fork 后发 Pull Request，请先读 [CONTRIBUTING.md](CONTRIBUTING.md)。

## 许可

本项目原创的代码、讲稿和图采用 [MIT 许可](LICENSE)。引用的文献与依赖（Lean、Mathlib 等）遵循各自的许可，原书及论文的版权归各自权利人。
