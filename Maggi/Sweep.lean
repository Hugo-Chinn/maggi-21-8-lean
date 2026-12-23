import Maggi.Pairs

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure dx]
  {ν : E → E} {A F : Set E} {x w v : E} {r L : ℝ} {φ : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compact_cutoff {K U : Set E} (hk : IsCompact K) (hu : IsOpen U) (inc : K ⊆ U)
    :
    ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ (∀ y, f y ∈ Icc (0:ℝ) 1) ∧
      (∀ y ∈ K, f y = 1) ∧ (∀ y ∉ U, f y = 0) := by
  refine hk.induction_on (p := fun S => ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ (∀ y, f y ∈ Icc (0:ℝ) 1) ∧
      (∀ y ∈ S, f y = 1) ∧ (∀ y ∉ U, f y = 0)) ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 0,contDiff_const,by simp,by simp,by simp⟩
  · rintro s t h ⟨f,hf,hb,hi,ho⟩
    exact ⟨f,hf,hb,fun y hy => hi y (h hy),ho⟩
  · rintro s t ⟨f,hf,hb,hi,ho⟩ ⟨g,hg,hc,hj,hp⟩
    refine ⟨fun y => 1-(1-f y)*(1-g y),contDiff_const.sub
      ((contDiff_const.sub hf).mul (contDiff_const.sub hg)),?_,?_,?_⟩
    · intro y
      have hm := mul_nonneg (sub_nonneg.mpr (hb y).2) (sub_nonneg.mpr (hc y).2)
      have hn := mul_le_of_le_one_right (sub_nonneg.mpr (hb y).2) (show 1-g y ≤ 1 by linarith [(hc y).1])
      constructor <;> dsimp only <;> linarith [(hb y).1]
    · intro y hy
      rcases hy with h | h
      · simp [hi y h]
      simp [hj y h]
    intro y hy
    simp [ho y hy,hp y hy]
  intro y hy
  obtain ⟨s,hs,hsu⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (inc hy))
  let b : ContDiffBump y := ⟨s/2,s,half_pos hs,half_lt_self hs⟩
  refine ⟨closedBall y (s/2),mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y (half_pos hs)),
    b,b.contDiff,fun _ => ⟨b.nonneg,b.le_one⟩,fun _ ha => b.one_of_mem_closedBall ha,?_⟩
  exact fun _ hy => b.zero_of_le_dist (le_of_not_gt fun ht => hy (hsu (mem_ball.mpr ht)))

theorem sweep_deriv (hφ : ContDiff ℝ 1 φ) (t : ℝ) (v x : E) (r : ℝ) (F : Set E) :
    HasDerivAt (fun s : ℝ => ∫ y in closedBall x r, φ (y-s • v) ∂dx.restrict F)
      (∫ y in closedBall x r, fderiv ℝ φ (y-t • v) (-v) ∂dx.restrict F) t := by
  let f := fun (s : ℝ) (y : E) => φ (y-s • v)
  let g := fun (s : ℝ) (y : E) => fderiv ℝ φ (y-s • v) (-v)
  have hd := hφ.continuous_fderiv le_rfl
  have hh := hφ.continuous
  have hc : Continuous (Function.uncurry g) := by unfold g Function.uncurry; fun_prop
  have hD := isCompact_closedBall x r
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hD).exists_bound_of_continuousOn hc.continuousOn
  have hi : IntegrableOn (f t) (closedBall x r) (dx.restrict F) :=
    ContinuousOn.integrableOn_compact hD (by unfold f; fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => C) one_pos ?_ hi ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s => (by unfold f; fun_prop : Continuous (f s)).aestronglyMeasurable
  · exact (by unfold g; fun_prop : Continuous (g t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
    exact fun s hs => hC (s,y) ⟨ball_subset_closedBall hs,hy⟩
  · exact integrableOn_const.mpr (.inr hD.measure_lt_top)
  apply Eventually.of_forall
  intro y s _
  have h : HasDerivAt (fun q : ℝ => y-q • v) (-v) s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_sub y
  exact ((hφ.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s h)

set_option maxHeartbeats 700000 in
omit [IsLocallyFiniteMeasure dx] in
theorem sweep_flux (h : Represents dx A F μ ν) (ha : closedBall x r ⊆ A)
    (hw : ‖w‖ = 1) (hl : 0 < L) (hv : ‖v‖^2 ≤ 2*L*⟪w,v⟫)
    (hc : ContDiff ℝ 1 φ) (hb : ∀ y, φ y ∈ Icc (0:ℝ) 1)
    (ho : ∀ y ∉ closedBall x r, φ y = 0) :
    (∫ y in closedBall x r, fderiv ℝ φ y (-v) ∂dx.restrict F) ≤
      L*cost μ ν (closedBall x r) w := by
  let X := fun y => φ y • (-v)
  have hs : tsupport X ⊆ closedBall x r := by
    apply closure_minimal _ isClosed_closedBall
    exact fun y hy => by by_contra hn; exact hy (by simp [X,ho y hn])
  have hx : ContDiff ℝ 1 X := hc.smul contDiff_const
  have hg := h.gaussGreen X hx (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x r) ((subset_tsupport _).trans hs)) (hs.trans ha)
  have eq (y : E) : LinearMap.trace ℝ E (fderiv ℝ X y).toLinearMap = fderiv ℝ φ y (-v) := by
    unfold X
    rw [((hc.differentiable le_rfl y).hasFDerivAt.smul_const (-v)).fderiv,rankTrace]
  simp_rw [eq] at hg
  have he : ∀ y ∉ closedBall x r, fderiv ℝ φ y (-v) = 0 := by
    intro y hy
    rw [← eq]
    have hz : fderiv ℝ X y = 0 := by
      by_contra hn
      exact hy (hs (tsupport_fderiv_subset ℝ (subset_tsupport _ hn)))
    simp [hz]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he,hg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x r)
      (f := fun y => ⟪X y,ν y⟫) (fun y hy => by simp [X,ho y hy]),cost,← integral_const_mul]
  have iν := h.toPolar.integrable (μ := μ) (measure_closedBall_lt_top (x := x) (r := r)).ne
  have i1 : IntegrableOn (fun _ => (1:ℝ)) (closedBall x r) μ :=
    integrableOn_const.mpr (.inr measure_closedBall_lt_top)
  have ix : IntegrableOn (fun y => ⟪X y,ν y⟫) (closedBall x r) μ := by
    refine Integrable.mono' (i1.const_mul ‖v‖)
      (hx.continuous.aestronglyMeasurable.inner iν.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae h.unit] with y hy
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    simp only [X,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb y).1,norm_neg,hy,mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb y).2
  apply integral_mono_ae ix ((i1.sub (Integrable.const_inner w iν)).const_mul L)
  filter_upwards [ae_restrict_of_ae h.unit] with y hy
  have hnorm : ‖L • w-v‖ ≤ L := by
    have hh := norm_sub_sq_real (L • w) v
    rw [norm_smul,hw,Real.norm_eq_abs,abs_of_pos hl,real_inner_smul_left] at hh
    nlinarith
  have he₁ := real_inner_le_norm (L • w-v) (ν y)
  have he₂ := real_inner_le_norm w (ν y)
  rw [inner_sub_left,real_inner_smul_left,hy,mul_one] at he₁
  rw [hw,hy,one_mul] at he₂
  simp only [X,real_inner_smul_left,inner_neg_left,Pi.sub_apply]
  exact (mul_le_mul_of_nonneg_left (by linarith : -⟪v,ν y⟫ ≤ L*(1-⟪w,ν y⟫)) (hb y).1).trans
    (mul_le_of_le_one_left (mul_nonneg hl.le (sub_nonneg.mpr he₂)) (hb y).2)

set_option maxHeartbeats 700000 in
theorem sweep_bound (h : Represents dx A F μ ν) (ha : closedBall x r ⊆ A)
    (hw : ‖w‖ = 1) (hl : 0 < L) (hv : ‖v‖^2 ≤ 2*L*⟪w,v⟫)
    (hc : ContDiff ℝ 1 φ) (hb : ∀ y, φ y ∈ Icc (0:ℝ) 1)
    (ho : ∀ y, φ y ≠ 0 → y ∈ ball x r ∧ y+v ∈ ball x r) :
    (∫ y in closedBall x r ∩ F, φ (y-v) ∂dx) ≤
      L*cost μ ν (closedBall x r) w + ∫ y in closedBall x r ∩ F, φ y ∂dx := by
  let B := closedBall x r
  let C := L*cost μ ν B w
  let G := fun t : ℝ => C*t - ∫ y in B, φ (y-t • v) ∂dx.restrict F
  have dh (t : ℝ) : HasDerivAt G
      (C - ∫ y in B, fderiv ℝ φ (y-t • v) (-v) ∂dx.restrict F) t := by
    exact (show HasDerivAt (fun s => C*s) C t by simpa using (hasDerivAt_id' t).const_mul C).sub (sweep_deriv hc t v x r F)
  have mono : MonotoneOn G (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (dh t).continuousAt.continuousWithinAt
    · exact fun t _ => (dh t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(dh t).deriv,sub_nonneg]
    let ψ := fun y : E => φ (y-t • v)
    have cp : ContDiff ℝ 1 ψ := hc.comp (contDiff_id.sub contDiff_const)
    have eq (y : E) : fderiv ℝ ψ y = fderiv ℝ φ (y-t • v) := by
      have hy : HasFDerivAt (fun z : E => z-t • v) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const _
      exact (((hc.differentiable le_rfl _).hasFDerivAt.comp y hy).fderiv)
    simp_rw [← eq]
    refine sweep_flux h ha hw hl hv cp (fun _ => hb _) ?_
    intro y hy
    by_contra hn
    obtain ⟨h₁,h₂⟩ := ho (y-t • v) hn
    have ht' : t ∈ Icc (0:ℝ) 1 := interior_subset ht
    have hm := convex_ball x r h₁ h₂ (sub_nonneg.mpr ht'.2) ht'.1 (sub_add_cancel 1 t)
    rw [show (1-t) • (y-t • v) + t • (y-t • v+v) = y by module] at hm
    exact hy (ball_subset_closedBall hm)
  have le := mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [G,B,C,mul_zero,zero_smul,sub_zero,mul_one,one_smul,
    Measure.restrict_restrict measurableSet_closedBall] at le
  linarith

end Maggi.Water
