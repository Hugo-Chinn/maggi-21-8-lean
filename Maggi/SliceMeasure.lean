import Maggi.SliceFTC

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {dx : Measure E} [dx.IsAddHaarMeasure]
  {m : ℕ} {v z : E} {A : Set E}

namespace Split
variable (s : Split v m)

def chart (z : E) : (Base m × ℝ) ≃ₜ E :=
  s.e.symm.toHomeomorph.trans (Homeomorph.addRight z)

def lift (z : E) (q : Base m) := s.e.symm (q,0) + z

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem lift_iso (z : E) : Isometry (s.lift z) := by
  apply Isometry.of_dist_eq
  intro q w
  rw [lift,lift,dist_add_right,dist_eq_norm,← map_sub,dist_eq_norm]
  have eq := s.norm_in (q-w) 0
  rw [show ((q,(0:ℝ)) - (w,0)) = (q-w,0) by simp]
  nlinarith [norm_nonneg (q-w), norm_nonneg (s.e.symm (q-w,0))]

def area (dx : Measure E) [dx.IsAddHaarMeasure] (z : E) : Measure E :=
  s.factor dx • (volume : Measure (Base m)).map (s.lift z)

theorem finite_area : IsLocallyFiniteMeasure (s.area dx z) := by
  have he := (s.lift_iso z).isClosedEmbedding
  haveI : IsLocallyFiniteMeasure ((volume : Measure (Base m)).map (s.lift z)) := by
    constructor
    intro x
    refine ⟨closedBall x 1,closedBall_mem_nhds x one_pos,?_⟩
    rw [Measure.map_apply he.continuous.measurable measurableSet_closedBall]
    exact (he.isCompact_preimage (isCompact_closedBall _ _)).measure_lt_top
  unfold area
  infer_instance

omit [FiniteDimensional ℝ E] in
theorem area_integral (g : E → ℝ) :
    (∫ y, g y ∂s.area dx z) = (s.factor dx : ℝ) * ∫ q, g (s.lift z q) := by
  rw [area,integral_smul_nnreal_measure, (s.lift_iso z).isClosedEmbedding.measurableEmbedding.integral_map]
  rfl

theorem volume_map (z : E) :
    dx = (s.factor dx) • (productVol m).map (s.chart z) := by
  rw [← Measure.map_smul,← (s.product_eq (dx := dx)).1,
    Measure.map_map (s.chart z).continuous.measurable s.e.continuous.measurable]
  have eq : (s.chart z) ∘ s.e = fun y => y+z := by
    ext y
    change s.e.symm (s.e y)+z = _
    rw [s.e.symm_apply_apply]
  rw [eq,Measure.IsAddRightInvariant.map_add_right_eq_self]

theorem below_integral (g : E → ℝ) :
    (∫ y in below z v, g y ∂dx) =
    (s.factor dx : ℝ) * ∫ p in univ ×ˢ Iic 0, g (s.chart z p) ∂productVol m := by
  have pre : (s.chart z) ⁻¹' below z v = univ ×ˢ Iic 0 := by
    ext p
    change ⟪v,s.e.symm p + z-z⟫ ≤ 0 ↔ p.1 ∈ univ ∧ p.2 ≤ 0
    simp [← s.axis]
  conv_lhs => rw [s.volume_map (dx := dx) z]
  rw [Measure.restrict_smul,integral_smul_nnreal_measure,
    (s.chart z).isClosedEmbedding.measurableEmbedding.setIntegral_map,pre]
  rfl

theorem scalar_flux {f : E → ℝ} (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (w : E) :
    (∫ y in below z v, fderiv ℝ f y w ∂dx) =
    ⟪v,w⟫ * ∫ y, f y ∂s.area dx z := by
  have cp : ContDiff ℝ 1 (s.chart z) :=
    s.e.symm.toContinuousLinearMap.contDiff.add contDiff_const
  have h := product_flux (hc.comp cp) (hs.comp_homeomorph (s.chart z)) (s.e w)
  have eq (p : Base m × ℝ) :
      fderiv ℝ (f ∘ (s.chart z)) p (s.e w) = fderiv ℝ f (s.chart z p) w := by
    have h₁ : HasFDerivAt (s.chart z) s.e.symm.toContinuousLinearMap p :=
      s.e.symm.toContinuousLinearMap.hasFDerivAt.add_const z
    rw [((hc.differentiable le_rfl _).hasFDerivAt.comp p h₁).fderiv,ContinuousLinearMap.comp_apply]
    simp
  simp_rw [eq,s.axis] at h
  rw [s.below_integral,s.area_integral,h,mul_left_comm]
  rfl

end Split
end Maggi.Water
