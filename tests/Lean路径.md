# Lean 主定理实际依赖摘录

以 Maggi.Water.theorem21_8_global 为起点，在本次由 Lean 提取的项目内声明引用图中做广度优先搜索。箭头由使用者指向所引用的声明。下面每行保留一条最短路径，省略公共命名空间。Dependencies.tsv 保存原始记录。

主定理的公理输出为 -- Maggi.Water.theorem21_8_global: #[propext, Quot.sound, Classical.choice]。

## 定理与局部化

- **SupMinimizer**　`theorem21_8_global` → `SupMinimizer`
- **supPerimeter**　`theorem21_8_global` → `local_patch` → `supPerimeter`
- **LocFinitePerimeter**　`theorem21_8_global` → `SupMinimizer` → `SupMinimizer.mk` → `LocFinitePerimeter`
- **local_patch**　`theorem21_8_global` → `local_patch`
- **represents_of_sup**　`theorem21_8_global` → `local_patch` → `SupMinimizer.toMinimizer` → `represents_of_sup`
- **reduced_iff_local**　`theorem21_8_global` → `reduced_iff_local`
- **theorem21_8**　`theorem21_8_global` → `theorem21_8`

## 拼接、定向薄层及加权密度

- **glue_of_haar**　`theorem21_8_global` → `theorem21_8` → `glue_of_haar`
- **choose_patch**　`theorem21_8_global` → `theorem21_8` → `glue_of_haar` → `choose_patch`
- **iso_of_gauss**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `iso_of_gauss`
- **tangent_of_translate**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `tangent_of_cuts` → `tangent_of_translate`
- **Represents.upper**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `tangent_of_cuts` → `tangent_of_translate` → `Represents.upper`
- **planes_of_haar**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `planes_of_haar`
- **single**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `bounds_of_glue` → `bounds_of_glue._proof_5` → `single`
- **density_one**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `MassBounds.estimates` → `MassBounds.estimates._proof_2` → `MassBounds.density_one`
- **seed_of_mass**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `MassBounds.estimates` → `MassBounds.estimates._proof_2` → `seed_of_mass`

## 第一变分及平均值

- **transport_of_green**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `transport_of_green`
- **first_variation**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `MassBounds.estimates` → `MassBounds.estimates._proof_2` → `first_variation`
- **probe_div**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `MassBounds.estimates` → `MassBounds.estimates._proof_2` → `balance_of_variation` → `probe_div`
- **balance_of_variation**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `MassBounds.estimates` → `MassBounds.estimates._proof_2` → `balance_of_variation`
- **Balance.mean**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.step` → `Balance.means` → `Balance.mean`
- **Balance.means**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.step` → `Balance.means`

## 核展开及改善

- **Means.cancel**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.step` → `improve` → `Means.linear` → `Means.cancel`
- **kernel_estimate**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.step` → `improve` → `moments` → `kernel_estimate`
- **moments**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.step` → `improve` → `moments`
- **Means.linear**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.step` → `improve` → `Means.linear`
- **Slab.orient**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.step` → `improve` → `Slab.orient`
- **improve**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.step` → `improve`
- **Estimates.step**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.step`

## 图像与例外集

- **Step.track**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `patch` → `Step.track`
- **Track.pair**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `patch` → `field_of_tracks` → `Track.pair`
- **Field.graph**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Field.graph`
- **Field.reduced**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `patch` → `Field.reduced`
- **Balance.lower**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.singular` → `Estimates.density` → `Balance.lower`
- **Estimates.singular**　`theorem21_8_global` → `theorem21_8` → `from_glue` → `from_bv` → `from_transport` → `conditional_21_8` → `Estimates.singular`

