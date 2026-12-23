import Maggi.Piola
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : E → E} {t : ℝ}
namespace Motion
variable (a : Motion X t)
include a in
omit [FiniteDimensional ℝ E] in
theorem jac_cont : Continuous (J X t) := by
  have hc := a.smooth.continuous_fderiv le_rfl
  unfold J strain
  fun_prop

include a in
theorem inv_cont : Continuous (fun y => Ring.inverse (J X t y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hu := a.unit y
  have hh : ContinuousAt (Ring.inverse : EndR E → EndR E) (J X t y) :=
    (contDiffAt_ringInverse ℝ (n := 1) hu.unit).continuousAt
  exact hh.comp (a.jac_cont.continuousAt (x := y))

include a in
theorem cof_cont : Continuous (fun y => cof (fderiv ℝ X y) t) :=
  (det_smooth.continuous.comp a.jac_cont).smul
    (ContinuousLinearMap.adjoint.continuous.comp a.inv_cont)

variable [MeasurableSpace E] [BorelSpace E] {dx μ : Measure E} [dx.IsAddHaarMeasure]
  [IsLocallyFiniteMeasure μ] {ν : E → E} {A F : Set E}

theorem flux (h : Represents dx A F μ ν) (ho : IsOpen A) (hx : tsupport X ⊆ A)
    {Y : E → E} (hc : ContDiff ℝ 1 Y) (hs : HasCompactSupport Y) (ha : tsupport Y ⊆ A) :
    (∫ y in a.e '' F, divergence Y y ∂dx) =
      ∫ y, ⟪Y (a.e y),cof (fderiv ℝ X y) t (ν y)⟫ ∂μ := by
  have hi := a.inv_cont
  have hy := hc.continuous.comp a.e.continuous
  have cu : Continuous (a.pull Y) :=
    (det_smooth.continuous.comp a.jac_cont).smul (hi.clm_apply hy)
  have cd : Continuous (a.source Y) :=
    (det_smooth.continuous.comp a.jac_cont).mul ((div_cont hc).comp a.e.continuous)
  have hk := a.e.isClosedEmbedding.isCompact_preimage hs.isCompact
  have hu : tsupport (a.pull Y) ⊆ a.e ⁻¹' tsupport Y := by
    refine closure_minimal ?_ hk.isClosed
    intro y hy'
    exact subset_tsupport Y (by intro hz; exact hy' (by simp [pull,hz]))
  have hd : HasCompactSupport (a.source Y) := by
    refine HasCompactSupport.of_support_subset_isCompact hk ?_
    intro y hy'
    exact div_supp (subset_tsupport _ (by intro hz; exact hy' (by simp [source,hz])))
  have sub := hu.trans ((preimage_mono (f := a.e) ha).trans (a.preimage hx).subset)
  rw [a.change dx h.measurableSet]
  refine (weak_green h ho cu cd (hk.of_isClosed_subset (isClosed_tsupport _) hu) hd sub
    (a.piola dx hc hs)).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  simp [pull,cof,J,real_inner_smul_left,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]

end Motion

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
  {W ν : E → E}

def total (μ : Measure E) (W : E → E) := μ.withDensity (fun y => ENNReal.ofReal ‖W y‖)
def direction (W : E → E) (y : E) := ‖W y‖⁻¹ • W y

omit [BorelSpace E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ] in
theorem total_polar (hw : AEStronglyMeasurable W μ) :
    Polar (total μ W) (direction W) := by
  have hh := hw.norm.aemeasurable.ennreal_ofReal
  refine ⟨(hw.norm.aemeasurable.inv.aestronglyMeasurable.smul hw).mono_ac (withDensity_absolutelyContinuous _ _),?_⟩
  apply (ae_withDensity_iff' hh).mpr
  filter_upwards with y hy
  have hn : 0 < ‖W y‖ := by
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hy)
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']

omit [BorelSpace E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ] in
theorem total_flux (hw : AEStronglyMeasurable W μ) (Y : E → E) :
    (∫ y, ⟪Y y,direction W y⟫ ∂total μ W) = ∫ y, ⟪Y y,W y⟫ ∂μ := by
  rw [total,integral_withDensity_eq_integral_toReal_smul₀ hw.norm.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : W y = 0
  · simp [hy]
  rw [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,← real_inner_smul_right,direction,
    smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),one_smul]

omit [BorelSpace E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ] in
omit [InnerProductSpace ℝ E] in
theorem total_real (hw : AEStronglyMeasurable W μ) {S : Set E} (hm : MeasurableSet S) :
    (total μ W).real S = ∫ y in S, ‖W y‖ ∂μ := by
  rw [measureReal_def,total,withDensity_apply _ hm,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => norm_nonneg (W y)) hw.norm.restrict]

end Maggi.Water
