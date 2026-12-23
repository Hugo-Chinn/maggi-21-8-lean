# 旧版柱形 excess 路线

本页仅记录旧版证明。新版入口和验证范围见 [README](README.md)。

**此旧版得到的是带三个额外输入的定理。** 总入口是 [Minimizer.conditional_21_8](Maggi/Theorem.lean)。[build.log](build.log) 记录了 Lean 输出的类型和公理检查。主定理在同一个陈述中量化所有实数 0 < γ < 1/2。

## 怎样运行

在本机项目目录中执行 `./check.sh`。脚本从源文件逐个重新编译全部模块，再检查 [Audit.lean](Audit.lean)。每一步均使用 `-DwarningAsError=true`。本机验证使用项目内的 Lean 4.19.0 与 Mathlib v4.19.0。

安装 elan 后进入仓库根目录。首次获取依赖需要网络，依赖版本见 [lake-manifest.json](lake-manifest.json)。

```sh
lake exe cache get
./check.sh
```

## 定理中的对象

- 环境空间 E 是有限维实内积空间，维数为 m+1，m ≥ 1。dx 取 Lebesgue 测度，代码允许任意加法 Haar 归一化。F 表示原题中的集合，A 是开集。
- [Represents](Maggi/Polar.lean) 采用带表示测度的分布定义。给定局部有限测度 μ 和 μ 几乎处处单位长度的可测法向 ν，对支集紧含于 A 的每个 C¹ 向量场 X，要求 F 上散度的体积分等于 X 与 ν 内积关于 μ 的积分。散度使用 Fréchet 导数的迹。没有从 BV 全变差上确界构造表示测度，也没有另证极分解存在唯一性。这里采用环境空间上局部有限的测度，并假设 μ 外正则。
- [Minimizer](Maggi/Perimeter.lean) 加入边界代表、Λ ≥ 0、有限正半径 r₀、Λr₀ ≤ 1 及对紧包含修改的局部周长比较。只使用闭包在 A 内且半径严格小于 r₀ 的球。Minimizer.defect 证明与所有此类竞争者的周长下确界之差至多是 Λ 倍球体积。
- [reducedBoundary](Maggi/Balls.lean) 用周长支撑和开球平均法向的单位极限定义。Polar.ball_limits 通过单调逼近开球和闭球证明两种极限等价，不要求 μ 给每个球面零质量。
- [AdaptedGraph](Maggi/Theorem.lean) 在边界子空间的邻域上使用真实的正交坐标，最后一轴是中心法向，水平空间取 ℝᵐ。图函数在开投影像上满足 Mathlib 的 ContDiffOn ℝ 1，且 Fréchet 导数满足 γ-Hölder 界。

## 从哪些输入能得到哪些结论

| 结论 | 还需的额外几何输入 | 关键定理 |
|---|---|---|
| μ 集中于约化边界，约化边界在 A 内包含于拓扑边界 | 无 | Polar.concentrated、Polar.reduced_eq、Minimizer.boundary |
| 约化点处周长上密度有界 | 无 | Represents.upper |
| 周长下密度有界、奇异集的 m 维 Hausdorff 测度为零 | Cuts | Cuts.lower、Minimizer.singular_null |
| 约化边界相对开、极限法向局部 γ-Hölder 连续 | Cuts、Improvement | Minimizer.build_patch、Minimizer.normals、Minimizer.relatively_open |
| 得到 C¹ 且导数 γ-Hölder 的局部图像 | Cuts、Improvement、Sheets | chart_of_normals、Minimizer.conditional_21_8 |

表中“无”指除对应的定义、维数和测度空间条件以外，不需要表内的三个额外输入。奇异集零测可以单独使用，不依赖倾斜改善或图像构造。

## 证明路线

1. [Polar.lean](Maggi/Polar.lean) 用 Besicovitch 微分定理处理向量值法向平均。单位方向 w 的积分代价是 1 − ⟪w,ν⟫ 的积分，已证明它等于 ‖ν−w‖²/2 的积分。Polar.deviation 以该积分控制平均法向到 w 的距离平方。
2. [Upper.lean](Maggi/Upper.lean) 缩放光滑截断向量场，使用 Gauss–Green 公式和体积缩放，得到 μ(B̄ᵣ) ≤ C rᵐ + cost(B̄₂ᵣ,u)。在约化点，第二项可以控制为 μ(B̄₂ᵣ) 的任意小倍数。二倍尺度归纳给出上界。
3. [Density.lean](Maggi/Density.lean) 将切球比较与极小性结合。较小相体积若为零，半径减半后周长也为零，与支撑条件矛盾。令 f 为较小相体积的 1/(m+1) 次幂。相对等周估计给出 f(s)ᵐ(t−s) ≤ D f(t)ᵐ⁺¹。noncollapse 在趋于 R/2 的半径序列上反证 f(R) ≥ cR。再用等周估计得到周长下界。[Perimeter.lean](Maggi/Perimeter.lean) 用这个下界和原有 Vitali 覆盖证明转移零测性。
4. [Excess.lean](Maggi/Excess.lean) 使用半高和底半径均为 3s 的开柱体，积分除以 sᵐ。与按柱体半径归一化相比多了常数 3ᵐ。代码验证闭公共球包含、缩小柱体的估计和邻近中心一致小的初始条件。
5. [Local.lean](Maggi/Local.lean) 用 1−2γ > 0 选择尺度 a，使 2Ca ≤ (a^γ)²，再选择误差权重。[Iteration.lean](Maggi/Iteration.lean) 用公共球对新旧方向做两次比较，在两个分支中得到下一尺度的方向和转角控制。由此构造 [Maggi.lean](Maggi.lean) 中全部 Patch 数据并完成迭代。初始半径 R 可以随中心改变。
6. [Frame.lean](Maggi/Frame.lean) 将斜率写成水平法向分量的负值除以竖直分量，证明斜率映射的 Lipschitz 界。用短弦正交法向推出投影分离和一阶余项估计，再经 graph_of_cones 得到导数与正则性。

## 剩余证明义务

以下三项以参数传入。Lean 尚未证明它们对所有满足题设的周长极小集成立。

- [Cuts](Maggi/Density.lean) 中的 iso 是球内相对等周不等式。cut 需要构造实际竞争集及其表示测度，控制对称差和新增切面代价。这里仍缺 BV 切片与截断理论。
- [Improvement](Maggi/Local.lean) 对所有充分小的固定缩放比例，在体积误差由 excess 控制时给出倾斜后的改善。常数与 γ 无关。此处仍缺关键的几何分析证明。choose_scale 和 Improvement.decay 已经处理从该估计到所需收缩参数的转换。
- [Sheets](Maggi/Theorem.lean) 要求在整片都属于约化边界时找到任意小的邻域，使其水平投影像开，且每条弦附近存在与弦正交的法向。这个条件很强，不能从法向连续性直接略过。它是这份代码选用的中间条件，仍需用边界单层性、方向单调性等几何论证处理。

公理审计只检查证明项依赖，定理参数不会因此消失。原书第 353 页未取得。这里的截断、迭代和坐标论证是独立整理的，未逐行核对原书该页。

[原书第 282 页](https://books.google.com/books?id=KvMgAwAAQBAJ&pg=PA282) · [第 351 页](https://books.google.com/books?id=KvMgAwAAQBAJ&pg=PA351) · [第 352 页](https://books.google.com/books?id=KvMgAwAAQBAJ&pg=PA352) · [第 354 页](https://books.google.com/books?id=Qc2LO2PD10gC&pg=PA354)
