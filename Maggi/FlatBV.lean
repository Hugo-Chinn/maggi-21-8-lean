import Maggi.SliceMeasure

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {dx : Measure E} [dx.IsAddHaarMeasure]
  {m : ℕ} {v z : E} {A : Set E}

namespace Split
variable (s : Split v m)

theorem green (hv : ‖v‖ = 1) :
    Represents dx A (below z v) (s.area dx z) (fun _ => v) := by
  refine ⟨⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => hv⟩,
    (isClosed_le (continuous_const.inner (continuous_id.sub continuous_const))
      continuous_const).measurableSet,?_⟩
  intro X hc hs _
  let b := stdOrthonormalBasis ℝ E
  let D := fun (u y : E) => ⟪u,fderiv ℝ X y u⟫
  have eq (y : E) : LinearMap.trace ℝ E (fderiv ℝ X y).toLinearMap =
      ∑ i, D (b i) y := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp [Matrix.trace,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,D]
  have comp (u : E) :
      (∫ y in below z v, D u y ∂dx) =
      ∫ y, ⟪v,u⟫*⟪u,X y⟫ ∂s.area dx z := by
    let L := innerSL ℝ u
    have cp : ContDiff ℝ 1 (L ∘ X) := L.contDiff.comp hc
    have cs : HasCompactSupport (L ∘ X) := hs.comp_left (map_zero L)
    have hd (y : E) : D u y = fderiv ℝ (L ∘ X) y u := by
      rw [(L.hasFDerivAt.comp y (hc.differentiable le_rfl y).hasFDerivAt).fderiv]
      rfl
    simp_rw [hd]
    rw [s.scalar_flux cp cs,integral_const_mul]
    rfl
  haveI := s.finite_area (dx := dx) (z := z)
  have hi (u : E) : Integrable (D u) dx := by
    have h := hc.continuous_fderiv le_rfl
    exact (by unfold D; fun_prop : Continuous (D u)).integrable_of_hasCompactSupport
      ((hs.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] E => ⟪u,T u⟫) (by simp))
  have hj (u : E) : Integrable (fun y => ⟪v,u⟫*⟪u,X y⟫) (s.area dx z) :=
    (continuous_const.mul (continuous_const.inner hc.continuous)).integrable_of_hasCompactSupport
      (hs.comp_left (g := fun y => ⟪v,u⟫*⟪u,y⟫) (by simp))
  simp_rw [eq]
  rw [integral_finset_sum _ (fun i _ => (hi (b i)).integrableOn)]
  simp_rw [comp]
  rw [← integral_finset_sum _ (fun i _ => hj (b i))]
  exact integral_congr_ae (Eventually.of_forall fun y =>
    (b.sum_inner_mul_inner v (X y)).trans (real_inner_comm _ _))

theorem area_mass (dx : Measure E) [dx.IsAddHaarMeasure] (z : E) {r : ℝ} (hr : 0 < r) :
    mass (s.area dx z) z r 0 = scale dx m * (r^m * ∫ q : Base m, weight 0 q) := by
  rw [mass,setIntegral_eq_integral_of_forall_compl_eq_zero (weight_zero hr),
    s.area_integral,(s.product_eq (dx := dx)).2.2]
  have h (q : Base m) : weight 0 (pos z r (s.lift z q)) = weight 0 (r⁻¹ • q) := by
    have d := (s.lift_iso z).dist_eq q 0
    have hz : s.lift z 0 = z := by simp [lift]
    rw [hz,dist_zero_right,dist_eq_norm] at d
    simp [weight,pos,norm_smul,d]
  simp_rw [h]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (weight 0) hr.le,
    smul_eq_mul,finrank_euclideanSpace_fin]

end Split

theorem weight_pos (m : ℕ) : 0 < ∫ q : Base m, weight 0 q := by
  have cp : Continuous (weight (0 : Base m)) := by unfold weight; fun_prop
  have hs : HasCompactSupport (weight (0 : Base m)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    intro y hy
    by_contra hn
    have h : 1 < ‖y‖ := by simpa [mem_closedBall] using hn
    exact hy (by rw [weight,sub_zero,max_eq_right (by nlinarith : 1/4-‖y‖^2 ≤ 0)]; ring)
  exact cp.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun _ => sq_nonneg _)
    (x := 0) (by norm_num [weight])

def planes_of_haar [Nontrivial E] (dx : Measure E) [dx.IsAddHaarMeasure]
    (A : Set E) (dim : Module.finrank ℝ E = m+1) : Planes dx A m where
  c := (scale dx m * ∫ q : Base m, weight 0 q)⁻¹
  hc := by
    obtain ⟨w,hw⟩ := exists_ne (0:E)
    let u := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      have h := norm_pos_iff.mpr hw
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h.ne']
    obtain ⟨s⟩ := split_exists dim hu
    rw [← (s.product_eq (dx := dx)).2.2]
    exact inv_pos.mpr (mul_pos (s.product_eq (dx := dx)).2.1 (weight_pos m))
  flat := by
    intro z v hv
    obtain ⟨s⟩ := split_exists dim hv
    refine ⟨s.area dx z,s.finite_area,s.green hv,?_⟩
    intro r hr
    have hp : 0 < scale dx m := (s.product_eq (dx := dx)).2.2 ▸ (s.product_eq (dx := dx)).2.1
    rw [s.area_mass dx z hr,← div_eq_inv_mul,div_eq_iff (mul_pos hp (weight_pos m)).ne']
    ring

end Maggi.Water
