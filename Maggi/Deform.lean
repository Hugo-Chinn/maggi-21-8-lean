import Maggi.AreaPath
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : E → E} {t : ℝ}

structure Motion (X : E → E) (t : ℝ) where
  e : E ≃ₜ E
  eq : ⇑e = flow X t
  smooth : ContDiff ℝ 1 X
  unit : ∀ y, IsUnit (strain (fderiv ℝ X y) t)
  pos : ∀ y, 0 < (strain (fderiv ℝ X y) t).det

omit [FiniteDimensional ℝ E] in
theorem flow_deriv (hc : ContDiff ℝ 1 X) (t : ℝ) (y : E) :
    HasFDerivAt (flow X t) (strain (fderiv ℝ X y) t) y :=
  (hasFDerivAt_id y).sub ((hc.differentiable le_rfl y).hasFDerivAt.const_smul t)

theorem motion_small [Nontrivial E] (hc : ContDiff ℝ 1 X) (hs : HasCompactSupport X) :
    ∀ᶠ t : ℝ in 𝓝 0, Nonempty (Motion X t) := by
  obtain ⟨M,b⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv le_rfl)
  have hm : 0 ≤ M := (norm_nonneg _).trans (b 0)
  have li := (convex_univ (𝕜 := ℝ) (E := E)).lipschitzOnWith_of_nnnorm_fderiv_le
    (C := ⟨M,hm⟩) (fun y _ => hc.differentiable le_rfl y) (fun y _ => b y)
  have hp : (0:ℝ) < (1:EndR E).det := by rw [det_one]; exact one_pos
  obtain ⟨d,hd,inc⟩ := Metric.mem_nhds_iff.mp
    ((det_smooth (E := E)).continuous.continuousAt.eventually (lt_mem_nhds hp))
  have hl : Tendsto (fun t : ℝ => ‖t‖*M) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto _ (𝓝 (0:ℝ)) _).norm.mul_const M
  filter_upwards [hl.eventually_lt_const one_pos,hl.eventually_lt_const hd] with t ht ht'
  have bd (y : E) : ‖t • fderiv ℝ X y‖ ≤ ‖t‖*M :=
    (norm_smul t _).le.trans (mul_le_mul_of_nonneg_left (b y) (norm_nonneg t))
  let K : ℝ≥0 := ⟨‖t‖*M,by positivity⟩
  let I := ContinuousLinearEquiv.refl ℝ E
  have app : ApproximatesLinearOn (flow X t) (I : EndR E) univ K := by
    intro y _ z _
    have le : ‖X y-X z‖ ≤ M*‖y-z‖ := by
      simpa [dist_eq_norm] using li.dist_le_mul y (mem_univ _) z (mem_univ _)
    change ‖y-t • X y-(z-t • X z)-(y-z)‖ ≤ ‖t‖*M*‖y-z‖
    rw [show y-t • X y-(z-t • X z)-(y-z) = -(t • (X y-X z)) by module,
      norm_neg,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left le (norm_nonneg _)
  have small : K < ‖(I.symm : EndR E)‖₊⁻¹ := by
    change K < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rw [ContinuousLinearMap.nnnorm_id,inv_one]
    exact ht
  refine ⟨⟨app.toHomeomorph _ (.inr small),rfl,hc,fun y =>
    isUnit_one_sub_of_norm_lt_one ((bd y).trans_lt ht),?_⟩⟩
  intro y
  apply inc
  rw [mem_ball,dist_eq_norm,strain,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact (bd y).trans_lt ht'

namespace Motion
variable (a : Motion X t)
omit [FiniteDimensional ℝ E] in
theorem deriv (y : E) :
    HasFDerivAt a.e (strain (fderiv ℝ X y) t) y := a.eq.symm ▸ flow_deriv a.smooth t y

omit [FiniteDimensional ℝ E] in
theorem back (y : E) :
    HasFDerivAt a.e.symm (Ring.inverse (strain (fderiv ℝ X (a.e.symm y)) t)) y := by
  let u := (a.unit (a.e.symm y)).unit
  have he := a.e.toPartialHomeomorph.hasFDerivAt_symm (f' := ContinuousLinearEquiv.ofUnit u)
    (a := y) (mem_univ _) (a.deriv _)
  rw [show strain (fderiv ℝ X (a.e.symm y)) t = (u : EndR E) from rfl, Ring.inverse_unit]
  exact he

theorem inverse_smooth : ContDiff ℝ 1 a.e.symm := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  let u := (a.unit (a.e.symm y)).unit
  have cp : ContDiff ℝ 1 a.e := by
    rw [a.eq]
    exact contDiff_id.sub (contDiff_const.smul a.smooth)
  exact a.e.toPartialHomeomorph.contDiffAt_symm (f₀' := ContinuousLinearEquiv.ofUnit u)
    (a := y) (mem_univ _) (a.deriv _) cp.contDiffAt

omit [FiniteDimensional ℝ E] in
theorem preimage {S : Set E} (hs : tsupport X ⊆ S) : a.e ⁻¹' S = S := by
  have eq (y : E) (hy : y ∉ S) : a.e y = y := by
    have hz : X y = 0 := by by_contra h; exact hy (hs (subset_tsupport X h))
    simp [a.eq,flow,hz]
  ext y
  change a.e y ∈ S ↔ y ∈ S
  constructor
  · intro h
    by_contra hn
    exact hn ((eq y hn) ▸ h)
  intro h
  by_contra hn
  exact hn ((congrArg (fun z => z ∈ S) (a.e.injective (eq _ hn))).mpr h)

end Motion
end Maggi.Water
