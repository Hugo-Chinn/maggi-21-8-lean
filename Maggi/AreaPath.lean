import Maggi.Jacobi
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_smooth : ContDiff ℝ 1 (fun T : EndR E => T.det) := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  simp_rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
    (contDiff_id.clm_apply contDiff_const)

def surfaceMap (B : EndR E) := B.det • ContinuousLinearMap.adjoint (Ring.inverse B)

theorem surface_smooth : ContDiffAt ℝ 1 (surfaceMap (E := E)) 1 := by
  have hi : ContDiffAt ℝ 1 (Ring.inverse : EndR E → EndR E) 1 :=
    contDiffAt_ringInverse ℝ (1 : (EndR E)ˣ)
  exact det_smooth.contDiffAt.smul
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp _ hi)

theorem at_zero_cof (T : EndR E) : cof T 0 = 1 := by
  simp [cof,strain,det_one,adj_one]

variable [MeasurableSpace E] [BorelSpace E] {dx μ : Measure E} [IsLocallyFiniteMeasure μ]
  {ν X : E → E} {A F : Set E} {x : E} {r : ℝ}
def areaPath (μ : Measure E) (ν X : E → E) (x : E) (r t : ℝ) :=
  ∫ y in ball x r, ‖cof (fderiv ℝ X y) t (ν y)‖ ∂μ

omit [BorelSpace E] [IsLocallyFiniteMeasure μ] in
theorem area_init (h : Polar μ ν) :
    areaPath μ ν X x r 0 = μ.real (ball x r) := by
  have eq : (fun y => ‖cof (fderiv ℝ X y) 0 (ν y)‖) =ᵐ[μ.restrict (ball x r)] fun _ => (1:ℝ) := by
    filter_upwards [ae_restrict_of_ae h.unit] with y hy
    simp [at_zero_cof,hy]
  rw [areaPath,integral_congr_ae eq,setIntegral_const,smul_eq_mul,mul_one]

omit [IsLocallyFiniteMeasure μ] in
theorem measurable_div (h : Polar μ ν) (hc : ContDiff ℝ 1 X) :
    AEStronglyMeasurable (fun y => divP (ν y) (fderiv ℝ X y)) μ := by
  let tr : EndR E →ₗ[ℝ] ℝ := {
    toFun := fun T => LinearMap.trace ℝ E T.toLinearMap
    map_add' := fun T U => (LinearMap.trace ℝ E).map_add T.toLinearMap U.toLinearMap
    map_smul' := fun a T => (LinearMap.trace ℝ E).map_smul a T.toLinearMap }
  have hd := hc.continuous_fderiv le_rfl
  have ev : Continuous (Function.uncurry (fun (T : EndR E) (u : E) => T u)) := by
    unfold Function.uncurry; fun_prop
  exact (tr.continuous_of_finiteDimensional.comp hd).aestronglyMeasurable.sub
    (h.measurable.inner (ev.comp_aestronglyMeasurable₂ hd.aestronglyMeasurable h.measurable))

set_option maxHeartbeats 900000 in
theorem area_rate (h : Polar μ ν) (hc : ContDiff ℝ 1 X)
    (hs : tsupport X ⊆ ball x r) :
    IntegrableOn (fun y => divP (ν y) (fderiv ℝ X y)) (closedBall x r) μ ∧
    HasDerivAt (areaPath μ ν X x r)
      (-(∫ y in closedBall x r, divP (ν y) (fderiv ℝ X y) ∂μ)) 0 := by
  let T := fderiv ℝ X
  let I := fun y => divP (ν y) (T y)
  let G := fun (t : ℝ) y => ‖cof (T y) t (ν y)‖
  have hd : Continuous T := hc.continuous_fderiv le_rfl
  obtain ⟨C,hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hd.continuousOn
  let M := |C|+1
  have hM : 0 < M := by unfold M; positivity
  have bound (y : E) (hy : y ∈ ball x r) : ‖T y‖ ≤ M :=
    (hC y (ball_subset_closedBall hy)).trans (by unfold M; linarith [le_abs_self C])
  obtain ⟨K,U,hu,lip⟩ := (surface_smooth (E := E)).exists_lipschitzOnWith
  obtain ⟨d,hp,hdu⟩ := Metric.mem_nhds_iff.mp hu
  have inside (t : ℝ) (ht : t ∈ ball (0:ℝ) (d/M)) (y : E) (hy : y ∈ ball x r) :
      strain (T y) t ∈ U := by
    apply hdu
    rw [mem_ball,dist_eq_norm,strain,sub_right_comm,sub_self,zero_sub,norm_neg]
    have hts : ‖t • T y‖ = ‖t‖ * ‖T y‖ := norm_smul t (T y)
    refine hts.trans_lt ?_
    rw [mem_ball,dist_zero_right,lt_div_iff₀ hM] at ht
    exact (mul_le_mul_of_nonneg_left (bound y hy) (norm_nonneg t)).trans_lt ht
  have gm : ∀ᶠ t in 𝓝 (0:ℝ), AEStronglyMeasurable (G t) (μ.restrict (ball x r)) := by
    filter_upwards [ball_mem_nhds (0:ℝ) (div_pos hp hM)] with t ht
    have cont : ContinuousOn (fun y => cof (T y) t) (ball x r) :=
      lip.continuousOn.comp (show ContinuousOn (fun y => strain (T y) t) _ by unfold strain; fun_prop)
        (fun y hy => inside t ht y hy)
    have ev : Continuous (Function.uncurry (fun (B : EndR E) (u : E) => B u)) := by
      unfold Function.uncurry; fun_prop
    exact (ev.comp_aestronglyMeasurable₂ (cont.aestronglyMeasurable measurableSet_ball)
      h.measurable.restrict).norm
  have gi : Integrable (G 0) (μ.restrict (ball x r)) := by
    refine (integrableOn_const.mpr (.inr measure_ball_lt_top) :
      IntegrableOn (fun _ => (1:ℝ)) (ball x r) μ).congr ?_
    filter_upwards [ae_restrict_of_ae h.unit] with y hy
    simp [G,at_zero_cof,hy]
  have res : Integrable (fun y => -I y) (μ.restrict (ball x r)) ∧
      HasDerivAt (areaPath μ ν X x r) (∫ y in ball x r, -I y ∂μ) 0 := by
    refine hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => (K:ℝ)*M)
      (div_pos hp hM) gm gi (measurable_div h hc).neg.restrict ?_
      (integrableOn_const.mpr (.inr measure_ball_lt_top)) ?_
    · filter_upwards [ae_restrict_of_ae h.unit,ae_restrict_mem measurableSet_ball] with y hy hb
      apply LipschitzOnWith.of_dist_le_mul
      intro t ht u hu
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← ContinuousLinearMap.sub_apply]
      have hh := lip.dist_le_mul _ (inside t ht y hb) _ (inside u hu y hb)
      rw [dist_eq_norm,dist_eq_norm,strain,strain,sub_sub_sub_cancel_left,← sub_smul,norm_smul] at hh
      refine ((cof (T y) t - cof (T y) u).le_opNorm (ν y)).trans ?_
      rw [hy,mul_one,Real.coe_nnabs,abs_of_nonneg (by positivity),dist_comm,dist_eq_norm]
      refine hh.trans ?_
      rw [mul_assoc,mul_comm M]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound y hb) (norm_nonneg _)) K.coe_nonneg
    filter_upwards [ae_restrict_of_ae h.unit] with y hy using surface_zero (T y) (ν y) hy
  have van (y : E) (hy : y ∉ ball x r) : I y = 0 := by
    simp [I,T,divP,fderiv_of_not_mem_tsupport ℝ (show y ∉ tsupport X from mt (@hs y) hy)]
  have ii : Integrable I μ := by
    have hi : IntegrableOn I (ball x r) μ := by
      change Integrable I (μ.restrict (ball x r))
      have hh : Integrable (-I) (μ.restrict (ball x r)) := res.1
      exact neg_neg I ▸ hh.neg
    have eq : (ball x r).indicator I = I := by
      funext y
      by_cases hy : y ∈ ball x r <;> simp [hy,show y ∉ ball x r → I y = 0 from van y]
    exact eq ▸ (integrable_indicator_iff measurableSet_ball).mpr hi
  refine ⟨ii.integrableOn,?_⟩
  change HasDerivAt _ (-(∫ y in closedBall x r, I y ∂μ)) _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => van y (fun hh => hy (ball_subset_closedBall hh))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero van,← integral_neg]
  exact res.2

end Maggi.Water
