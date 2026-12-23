import Maggi.LayerCost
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


variable {a : E → ℝ}

def sourceTerm (a : E → ℝ) (X : E → E) (y : E) := fderiv ℝ a y (X y)

theorem source_integrable (dx : Measure E) [IsLocallyFiniteMeasure dx] (ha : ContDiff ℝ 1 a)
    (hc : ContDiff ℝ 1 X) (hs : HasCompactSupport X) : Integrable (sourceTerm a X) dx := by
  have ht : Continuous (sourceTerm a X) :=
    (ha.continuous_fderiv le_rfl).clm_apply hc.continuous
  apply ht.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hs.isCompact
  intro y hy
  exact subset_tsupport X (by intro hz; exact hy (by simp [sourceTerm,hz]))

omit [IsLocallyFiniteMeasure μ] in
theorem weighted_green (h : Represents dx A F μ ν) (hc : ContDiff ℝ 1 X)
    (hs : HasCompactSupport X) (hk : IsCompact K) (ki : K ⊆ A)
    (ha : ContDiff ℝ 1 a) (su : tsupport a ⊆ K) :
    (∫ y in F, a y * divergence X y ∂dx) =
      (∫ y in K, a y * ⟪X y,ν y⟫ ∂μ) - ∫ y in F, sourceTerm a X y ∂dx := by
  let Y := fun y => a y • X y
  have sc : tsupport Y ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    exact su (subset_tsupport _ (by intro hz; exact hy (by simp [Y,hz])))
  have eq (y : E) : divergence Y y = a y * divergence X y + sourceTerm a X y := by
    unfold divergence Y sourceTerm
    rw [((ha.differentiable le_rfl y).hasFDerivAt.smul
      (hc.differentiable le_rfl y).hasFDerivAt).fderiv,map_add,map_smul,smul_eq_mul]
    rw [show traceOp ((fderiv ℝ a y).smulRight (X y)) = _ from rankTrace _ _]
  have gg : (∫ y in F, divergence Y y ∂dx) = ∫ y, ⟪Y y,ν y⟫ ∂μ :=
    h.gaussGreen Y (ha.smul hc) hs.smul_left (sc.trans ki)
  have ii := (ha.continuous.mul (div_cont hc)).integrable_of_hasCompactSupport
    (μ := dx) ((show HasCompactSupport a from hk.of_isClosed_subset
      (isClosed_tsupport _) su).mul_right)
  simp_rw [eq] at gg
  rw [integral_add ii.integrableOn (source_integrable _ ha hc hs)] at gg
  rw [eq_sub_iff_add_eq,gg,setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun y hy => by
    have hz : a y = 0 := by by_contra h'; exact hy (su (subset_tsupport _ h'))
    simp [hz])]
  simp [Y,real_inner_smul_left]

theorem flux_int (p : Polar μ ν) (hc : Continuous X) (hk : IsCompact K)
    (ha : Continuous a) (hn : ∀ y, 0 ≤ a y) :
    IntegrableOn (fun y => a y * ⟪X y,ν y⟫) K μ := by
    refine Integrable.mono' ((ha.mul hc.norm).continuousOn.integrableOn_compact hk)
      (ha.aestronglyMeasurable.mul (hc.aestronglyMeasurable.inner p.measurable)).restrict ?_
    filter_upwards [ae_restrict_of_ae p.unit] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn y)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (by simp [hy])) (hn _)

theorem flux_le (p : Polar μ ν) (hc : Continuous X) (hk : IsCompact K)
    (hx : ∀ y ∈ K, ‖X y‖ ≤ b) (ha : Continuous a) (hn : ∀ y, 0 ≤ a y) :
    (∫ y in K, a y * ⟪X y,ν y⟫ ∂μ) ≤ (∫ y in K, a y ∂μ)*b := by
  rw [← integral_mul_const]
  have hi := flux_int p hc hk ha hn
  refine integral_mono_ae hi ((ha.continuousOn.integrableOn_compact hk).mul_const _) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet,ae_restrict_of_ae p.unit] with y hy he
  apply mul_le_mul_of_nonneg_left _ (hn _)
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by simpa [he] using hx y hy))

end Maggi.Water
