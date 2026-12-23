import Maggi.WeightedBV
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


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem blend_smooth (d t : ℝ) (hu : ContDiff ℝ 1 u) : ContDiff ℝ 1 (blend d u t) :=
  smoothTransition.contDiff.comp ((hu.sub contDiff_const).div_const d)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem blend_deriv (hd : 0 < d) (t : ℝ) (hu : ContDiff ℝ 1 u)
    (hl : ∀ y, ‖fderiv ℝ u y‖ ≤ L) (y : E) (h : ‖X y‖ ≤ b) :
    |sourceTerm (blend d u t) X y| ≤ L*b*blendRate d u t y := by
  have hh := (((hu.differentiable le_rfl y).hasFDerivAt.sub_const t).const_smul d⁻¹)
  have ds := ((smoothTransition.contDiff (n := 1)).differentiable le_rfl
    ((u y-t)/d)).hasDerivAt
  have hx : HasFDerivAt (fun z => (u z-t)/d) (d⁻¹ • fderiv ℝ u y) y := by
    simpa only [smul_eq_mul,div_eq_inv_mul] using hh
  have hh' := ds.comp_hasFDerivAt y hx
  have he : sourceTerm (blend d u t) X y = blendRate d u t y * fderiv ℝ u y (X y) := by
    unfold sourceTerm blendRate stepRate
    change fderiv ℝ (smoothTransition ∘ fun z => (u z-t)/d) y (X y) = _
    rw [hh'.fderiv]
    simp [div_eq_mul_inv,mul_assoc]
  rw [he,blendRate,abs_mul,abs_of_nonneg (rate_positive hd (u y) t),mul_comm (L*b)]
  apply mul_le_mul_of_nonneg_left _ (rate_positive hd (u y) t)
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ u y).le_opNorm _).trans
    (mul_le_mul (hl _) h (norm_nonneg _) ((norm_nonneg _).trans (hl y)))

theorem symm_source {g f : E → ℝ} (hf : MeasurableSet F) (hh : MeasurableSet H)
    (hk : IsCompact K) (hi : Integrable f dx) (hc : Continuous g)
    (hz : ∀ y ∉ K, f y = 0) (h : ∀ y ∈ K, |f y| ≤ g y) :
    (∫ y in F, f y ∂dx) - (∫ y in H, f y ∂dx) ≤ (∫ y in (F ∆ H) ∩ K, g y ∂dx) := by
  classical
  have m := (hf.symmDiff hh).inter hk.measurableSet
  rw [← integral_indicator hf,← integral_indicator hh,← integral_indicator m,
    ← integral_sub (hi.indicator hf) (hi.indicator hh)]
  apply integral_mono ((hi.indicator hf).sub (hi.indicator hh))
    (integrable_indicator_iff m |>.mpr ((hc.continuousOn.integrableOn_compact hk).mono_set
      inter_subset_right))
  intro y
  simp only [Pi.sub_apply]
  by_cases hy : y ∈ K
  · have q := abs_le.mp (h y hy)
    by_cases a : y ∈ F <;> by_cases c : y ∈ H <;>
      simp [Set.mem_symmDiff,a,c,hy] <;> linarith
  by_cases a : y ∈ F <;> by_cases c : y ∈ H <;> simp [a,c,hy,hz y hy]

end Maggi.Water
