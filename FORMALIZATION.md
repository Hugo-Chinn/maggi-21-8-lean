# Maggi Theorem 21.8 的 Lean 4 证明

建议从 [Maggi.Water.theorem21_8_global](Maggi/Global218.lean) 读起。这个入口用光滑测试场散度积分的上确界定义周长，直接在整个开集 $A$ 上陈述正则性。Lean 输出的完整类型与公理依赖见 [编译日志](build.log)，搜索 `theorem21_8_global`。

**显式参数只有三个**，即 `h : SupMinimizer dx A F Λ r₀`、`dim : Module.finrank ℝ E = m+1` 和 `hm : 0 < m`。其中 $E$ 是有限维实内积空间，配备 Borel 可测结构，$dx$ 为加法 Haar 测度，$F$ 是研究的集合。假设不要求提供周长测度、单位法向、第一变分公式、拼接不等式或平面归一化常数。

定理证明了 $A$ 内约化边界包含于拓扑边界、在其中相对开，每个约化点附近的边界为任意指数 $0<γ<1/2$ 的 $C^{1,γ}$ 图像，其余边界的 $m$ 维 Hausdorff 测度为零。

课堂准备可先看[水滴主题 90 分钟展示与证明对照](WATERDROP.md)。

## 从上确界定义到整个开集

1. [SupMinimizer](Maggi/SupPerimeter.lean) 给出集合可测、$A$ 开、每个紧子集上的变差有限、$Λ≥0$、$0<r₀<∞$、$Λr₀≤1$、标准边界代表和球内几乎极小性。比较针对紧包含修改，使用可测竞争集和上确界周长。边界代表条件防止修改零测集任意改变拓扑边界。
2. Claude Code 补写了 [SupPerimeter](Maggi/SupPerimeter.lean)。对每个开集 $U$ 满足 $\overline U$ 紧且包含于 $A$，先在 $U$ 构造有限测度和单位法向的 Gauss–Green 表示，再证明内部开集上的测度等于上确界周长。由此得到局部入口 `theorem21_8_sup`。该文件中的半空间例子检验了分布式入口的假设确实可满足。
3. [LocalAgreement](Maggi/LocalAgreement.lean) 证明任何两个这样的表示在共同内球上的平均法向相同。分母由上确界周长确定，分子用紧支光滑函数逼近球的示性函数，对任意固定向量取内积后应用 Gauss–Green。故 `localAvg` 在充分小的半径上一致，`supReduced` 和 `supNormal` 与每个局部表示的约化边界、法向都相符。大半径上没有可用表示时设置的零值不影响极限。
4. [GlobalChart](Maggi/GlobalChart.lean) 将局部图像提升为相对整个边界的邻域图像。[Global218](Maggi/Global218.lean) 用局部一致性推出相对开性，用可数子覆盖推广奇异集零测。这样允许周长在趋近 $A$ 的边界时发散，无须在环境空间另给一份全局局部有限测度。

可在 [Lean 声明引用路径](tests/Lean路径.md) 查看主定理到各个关键引理的依赖。

[半空间检验](Maggi/SupExample.lean) 还直接验证了上确界入口的非空性。对任意方向和平移的半空间，取 $Λ=0$、$r₀=1$，用常向量乘以内部截断作为竞争集的上确界测试场，得到极小性。再将平面周长限制在局部球内，验证平面上的指定点属于 `supReduced`。

## 分布式中间定理

[theorem21_8](Maggi/Theorem218.lean) 可直接用于已有分布表示的情形。

- [Represents](Maggi/Polar.lean) 用局部有限测度 $μ$ 和 $μ$ 几乎处处单位的外法向 $ν$ 表示分布导数，约定 $Dχ_F=-νμ$。对紧支撑在 $A$ 的 $C^1$ 向量场，$F$ 上的散度积分等于边界通量。
- [Minimizer](Maggi/Perimeter.lean) 给出上述表示、开集、边界代表、$Λ≥0$、$0<r₀<∞$、$Λr₀≤1$ 以及对紧包含修改的周长比较。体积取实内积空间上的加法 Haar 测度，允许通常的 Lebesgue 归一化。周长测度假定在环境空间局部有限。外正则性由 Mathlib 从环境空间和测度条件推出，空间非平凡性由维数推出。
- [reducedBoundary](Maggi/Balls.lean) 使用支撑和开球平均法向的单位极限。代码证明开球和闭球平均的定义等价。[AdaptedGraph](Maggi/Theorem.lean) 使用中心法向的正交补作为水平空间，以实际的 Fréchet 导数及其 Hölder 界表达正则性。
- [旧版证明](EXCESS.md) 以 Cuts、Improvement、Sheets 为参数。新版通过 Glue.cuts 构造 Cuts。新版直接证明薄层改善和局部单层图像，未另证旧版的柱形 excess 改善命题或 Sheets 中精确的弦正交条件。

## 三个前提如何消去

[原入口 from_bv](Maggi/Foundation.lean) 保留为中间引理。[from_glue](Maggi/FromGlue.lean) 调用下表第一、三项，分布式入口调用第二项。以下结果均在工程内部构造。

| 证明入口 | 数学内容 | 在证明中的用途 |
|---|---|---|
| [transport_of_green](Maggi/FlowCost.lean) | 对 $Φ_t=I-tX$，证明小正时间单射，像集具有周长表示，周长在零点的导数为负切向散度积分，且对称差体积的一阶上界为 $∫‖X‖dμ$，并验证可积性 | 与实际竞争集的比较给出弱第一变分 |
| [glue_of_haar](Maggi/Gluing.lean) | 两个有周长表示的集合，或以常值相为参照，用紧支撑 Lipschitz 权重选出一个竞争集。需证明该集合的表示、修改范围、体积控制及加权周长估计 | 挖空或填满小球，比较近似平坦的集合与半空间 |
| [planes_of_haar](Maggi/FlatBV.lean) | 对任意单位向量和任意平移的半空间构造常外法向的 Gauss–Green 表示，并给出统一正常数 $c$ 使中心径向加权面积乘以 $c$ 等于 $r^m$ | 确定参照平面的质量单位 |

Glue 是这里证明的 BV 拼接引理。它要求对权重 $0≤φ≤1$ 和球 $B$，以 $H$ 为参照找到 $G$，满足

$$
P(G;B)+∫φ\,dμ_F ≤ P(F;B)+∫φ\,dμ_H+\operatorname{Lip}(φ)\,|(F△H)∩B|.
$$

拼接取 $K=\operatorname{supp}φ$，在 $φ>t$ 处使用 $H$，其余使用 $F$。证明分为两部分。

1. [WeightedBV](Maggi/WeightedBV.lean) 和 [PatchBound](Maggi/PatchBound.lean) 对两相分别应用 Gauss–Green。光滑截断的梯度只在两相的对称差上产生误差。[Level](Maggi/Level.lean) 控制导数对阈值的积分，[LayerCost](Maggi/LayerCost.lean) 用 Fubini 估计平均代价。[SelectLevel](Maggi/SelectLevel.lean) 通过 Fatou 引理选出一个对所有测试场通用的阈值。[ChoosePatch](Maggi/ChoosePatch.lean) 将平滑近似的估计传到实际集合。
2. [ScalarMass](Maggi/ScalarMass.lean) 用 Hahn–Banach 与 Riesz–Markov–Kakutani 表示定理构造紧集上的控制测度。[LocalDual](Maggi/LocalDual.lean) 在 $L^2$ 中表示线性泛函，[LocalPolar](Maggi/LocalPolar.lean) 给出极分解。[Repair](Maggi/Repair.lean) 保留 $K$ 外原有测度，在 $K$ 内使用新测度，得到竞争集的完整表示和周长上界。这里构造的是拼接集合的表示，初始集合的表示在上确界入口由 SupPerimeter 局部构造。

变形部分由 [Jacobi](Maggi/Jacobi.lean) 与 [AreaPath](Maggi/AreaPath.lean) 计算行列式和面积导数，[WeakGreen](Maggi/WeakGreen.lean) 与 [Piola](Maggi/Piola.lean) 处理弱散度换元，[ImageBV](Maggi/ImageBV.lean) 构造像集的周长表示。[TestVolume](Maggi/TestVolume.lean) 和 [DualVolume](Maggi/DualVolume.lean) 将光滑测试积分的变化转成对称差体积估计。

平面部分由 [SliceFrame](Maggi/SliceFrame.lean) 分解 Haar 测度，[SliceFTC](Maggi/SliceFTC.lean) 和 [SliceMeasure](Maggi/SliceMeasure.lean) 通过 Fubini 与微积分基本定理计算通量。[FlatBV](Maggi/FlatBV.lean) 得到任意方向和平移半空间的表示及统一的径向质量归一化。

## 证明导读

### 1. 从分布公式到相对等周和半空间极限

[Sweep](Maggi/Sweep.lean) 对移动截断函数 $φ(y-tv)$ 的体积分求导，用 Gauss–Green 估计导数。[Translate](Maggi/Translate.lean) 利用紧集逼近得到单向平移估计。对单位向量 $w$，若 $‖v‖²≤2L⟨w,v⟩$，则在球内从外相沿 $v$ 平移进入内相的点集体积至多为

$$
L∫_{\overline B}(1-⟨w,ν⟩)\,dμ .
$$

[Count](Maggi/Count.lean) 和 [Isoperimetry](Maggi/Isoperimetry.lean) 取小球体积为少数相体积的两倍。每个少数相点附近都有足够多的异相点。用 Fubini 分别按起点和位移统计这些点对，得到球内相对等周不等式。此步仅用分布表示和欧氏体积性质。

[Glue.cuts](Maggi/Glue.lean) 用径向折线截断，选择挖空或填满少数相。[Density](Maggi/Density.lean) 的反向迭代给出两相体积下界，[Phases](Maggi/Phases.lean) 将它推广到每相的闭包。若约化点附近的相次序违背定向薄层，就有许多沿极限外法向的反向跨相点对。[Pairs](Maggi/Pairs.lean) 和 [Blowup](Maggi/Blowup.lean) 用上述单向平移估计与约化点法向极限排除这种情况。由此证明 TangentLaw，没有假设边界已经光滑。

### 2. 为什么极限只有一份平面面积

[Strip](Maggi/Strip.lean) 沿法向平移薄层，构造互不相交的副本，控制与半空间的体积差。[Calibration](Maggi/Calibration.lean) 用常向量场乘以光滑截断证明半空间的周长极小性。[Multiplicity](Maggi/Multiplicity.lean) 把 Glue 分别用于两个比较方向。令 $K(p,u)=(1/4-‖u-p‖²)_+²$，则只要薄层足够窄，所有内侧边界中心 $z$ 都有

$$
\left|\frac{c}{r^m}∫K(0,(y-z)/r)\,dμ(y)-1\right|≤τ .
$$

[Reduction](Maggi/Reduction.lean) 的 density_one 在约化点取极限。[Seed](Maggi/Seed.lean) 再把标量初值推广到连续函数。这里得到的是证明所需的加权密度，未额外声明普通球密度定理。

### 3. 第一变分、平均值和改善

[Flow](Maggi/Flow.lean) 将 Transport 与极小性比较结合。[TestField](Maggi/TestField.lean) 直接计算测试场的导数和投影散度 $\operatorname{tr}D X-⟨ν,DXν⟩$。这里只使用单位向量，未调用边界切平面的存在性。[Variation](Maggi/Variation.lean)、[Radial](Maggi/Radial.lean) 和 [Balance](Maggi/Balance.lean) 给出带误差的加权平均值不等式。

这份 Lean 证明采用有限尺度的径向核估计。对归一化高度 $h$ 分别使用 $1+h$ 与 $1-h$，[Mean](Maggi/Mean.lean) 消去常数项。[Kernel](Maggi/Kernel.lean) 直接对核作一次展开，得到高度的线性近似，误差至多为 $4τ+10Ma²$。取 $q=a^γ$、$40Ma≤q$、$τ=qa/16$，得到 [Transfer](Maggi/Transfer.lean) 中的薄层改善。此做法省去抽取调和极限子列的步骤。未取得原书第 353 页，本项目没有逐行复原该页证明。

### 4. 单层性与正则性

[Zoom](Maggi/Zoom.lean) 迭代并比较不同中心的定向薄层，得到法向的 Hölder 控制及弦的一阶余项。[Projection](Maggi/Projection.lean) 证明投影覆盖开圆盘，[Graph](Maggi/Graph.lean) 给出单值图像及导数。[Identify](Maggi/Identify.lean) 先在几乎处处识别法向，再用球平均推广到整片边界。奇异集零测由周长下界、法向微分定理和覆盖估计推出。

## 运行与审计

本机使用 Lean 4.19.0 与 Mathlib v4.19.0。在项目目录执行 `./check.sh`，脚本逐模块从源码重编译，并将警告视作错误。随后运行 [Audit.lean](Audit.lean) 和 [SupExample.lean](Maggi/SupExample.lean)，检查主定理类型、证明项公理依赖及半空间例子。公理检查不会消除定理的显式参数。

安装 elan 后进入仓库根目录。首次获取依赖需要网络，依赖版本见 [lake-manifest.json](lake-manifest.json)。

```sh
lake exe cache get
./check.sh
```
