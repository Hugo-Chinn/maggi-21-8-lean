import Maggi.SourceBound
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


def mixed (dx μ : Measure E) (F H K : Set E) (ν X : E → E) (a : E → ℝ) :=
  (∫ y in H, a y * divergence X y ∂dx) - (∫ y in F, a y * divergence X y ∂dx) +
    ∫ y in K, ⟪X y,ν y⟫ ∂μ

variable (h : Represents dx A F μ ν) (p : Represents dx A H σ η)
  (hk : IsCompact K) (ki : K ⊆ A)
  (hc : ContDiff ℝ 1 X) (hs : HasCompactSupport X) (hx : ∀ y ∈ K, ‖X y‖ ≤ b)

include h p hk ki hc hs hx in
theorem mixed_bound (hd : 0 < d) (hu : ContDiff ℝ 1 u)
    (hl : ∀ y, ‖fderiv ℝ u y‖ ≤ L) (su : tsupport (blend d u t) ⊆ K) :
    mixed dx μ F H K ν X (blend d u t) ≤ expense dx μ σ K ((F ∆ H) ∩ K) L d u t * b := by
  let a := blend d u t
  have ca := blend_smooth d t hu
  have na (y : E) : 0 ≤ a y := smoothTransition.nonneg _
  have nb (y : E) : 0 ≤ 1 - a y := sub_nonneg.mpr (smoothTransition.le_one _)
  have hh := flux_le p.toPolar hc.continuous hk hx ca.continuous na
  have hf := flux_le h.toPolar hc.continuous hk hx (continuous_const.sub ca.continuous) nb
  have eq (y : E) : (1 - a y)*⟪X y,ν y⟫ = ⟪X y,ν y⟫ - a y*⟪X y,ν y⟫ := by ring
  change (∫ y in K, (1 - a y) * ⟪X y,ν y⟫ ∂μ) ≤ (∫ y in K, 1 - a y ∂μ)*b at hf
  simp_rw [eq] at hf
  rw [integral_sub (normal_int h.toPolar hc.continuous hs).integrableOn
    (flux_int h.toPolar hc.continuous hk ca.continuous na),
    integral_sub (integrableOn_const.mpr (.inr hk.measure_lt_top))
      (ca.continuous.continuousOn.integrableOn_compact hk),
    setIntegral_const,smul_eq_mul,mul_one] at hf
  have ct : Continuous (blendRate d u t) :=
    (rate_continuous d hu.continuous).comp (continuous_const.prodMk continuous_id)
  have zero (y) (hy : y ∉ K) : sourceTerm a X y = 0 := by
    have n : y ∉ tsupport a := mt (@su y) hy
    rw [sourceTerm,fderiv_of_not_mem_tsupport ℝ n]; rfl
  have term := symm_source h.measurableSet p.measurableSet hk (source_integrable dx ca hc hs)
    (continuous_const.mul ct) zero (fun y hy => blend_deriv hd t hu hl y (hx y hy))
  rw [integral_const_mul] at term
  unfold mixed expense budget
  rw [weighted_green p hc hs hk ki ca su,weighted_green h hc hs hk ki ca su]
  unfold a at *
  linarith only [term,hh,hf]

end Maggi.Water
