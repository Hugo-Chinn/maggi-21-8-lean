import Maggi.PatchBound
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ σ : Measure E}
  [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure σ] [dx.IsAddHaarMeasure]
  {K A F G H : Set E} {ν η X : E → E} {C : ℝ}

variable {u φ : E → ℝ} {S : Set E} {d L e t b : ℝ}
open Real


def joint (F H : Set E) (φ : E → ℝ) (t : ℝ) :=
  (H ∩ {y | t < φ y}) ∪ (F \ {y | t < φ y})

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem joint_sub (F H : Set E) (φ : E → ℝ) (ht : 0 < t) :
    F ∆ joint F H φ t ⊆ (F ∆ H) ∩ tsupport φ := by
  intro y hy
  by_cases h : t < φ y
  · refine ⟨?_,subset_tsupport _ (ht.trans h).ne'⟩
    simpa [Set.mem_symmDiff,joint,h] using hy
  simp [Set.mem_symmDiff,joint,h] at hy

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem joint_meas (hf : MeasurableSet F) (hh : MeasurableSet H) (hc : Continuous φ) (t : ℝ) :
    MeasurableSet (joint F H φ t) := by
  have m := measurableSet_lt (measurable_const (a := t)) hc.measurable
  exact (hh.inter m).union (hf.diff m)

omit [IsLocallyFiniteMeasure μ] in
theorem mixed_limit (hf : MeasurableSet F) (hh : MeasurableSet H) (hφ : Continuous φ)
    (hc : ContDiff ℝ 1 X) (hs : HasCompactSupport X)
    (a : ℕ → E → ℝ) (ha : ∀ n, Continuous (a n)) (hb : ∀ n y, a n y ∈ Icc (0:ℝ) 1)
    (ht : ∀ y, ∀ᶠ n in atTop, a n y = if t < φ y then 1 else 0) :
    Tendsto (fun n => mixed dx μ F H K ν X (a n)) atTop
      (𝓝 (patchCost dx μ ν X F (joint F H φ t) K)) := by
  classical
  let V := fun y => if t < φ y then divergence X y else 0
  have hi := div_int dx hc hs
  have hv : Integrable V dx :=
    hi.indicator (measurableSet_lt (measurable_const (a := t)) hφ.measurable)
  have lim (S : Set E) :
      Tendsto (fun n => ∫ y in S, a n y * divergence X y ∂dx)
        atTop (𝓝 (∫ y in S, V y ∂dx)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖divergence X y‖)
      (fun n => ((ha n).mul (div_cont hc)).aestronglyMeasurable)
      hi.norm.integrableOn (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_)
    · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hb n y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb _ _).2
    filter_upwards [ht y] with n hn
    rw [hn]
    by_cases h : t < φ y <;> simp [V,h]
  have eq : (∫ y in H, V y ∂dx) - (∫ y in F, V y ∂dx) =
      (∫ y in joint F H φ t, divergence X y ∂dx) - ∫ y in F, divergence X y ∂dx := by
    have mg := joint_meas hf hh hφ t
    rw [← integral_indicator hh,← integral_indicator hf,← integral_indicator mg,
      ← integral_indicator hf,← integral_sub (hv.indicator hh) (hv.indicator hf),
      ← integral_sub (hi.indicator mg) (hi.indicator hf)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : t < φ y <;> by_cases f : y ∈ F <;> by_cases g : y ∈ H <;>
      simp [V,joint,h,f,g]
  unfold mixed patchCost
  rw [← eq]
  exact ((lim H).sub (lim F)).add tendsto_const_nhds

end Maggi.Water
