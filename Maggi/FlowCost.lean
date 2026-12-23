import Maggi.DualVolume
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ : Measure E} [IsLocallyFiniteMeasure μ]
  {ν X : E → E} {A F : Set E} {x : E} {r : ℝ}
variable [dx.IsAddHaarMeasure] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem cof_small (hc : ContDiff ℝ 1 X) (hs : HasCompactSupport X) {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ y, ‖cof (fderiv ℝ X y) t‖ ≤ 1+δ := by
  have ho : ‖surfaceMap (1:EndR E)‖ < 1+δ := by
    rw [surfaceMap,det_one,Ring.inverse_one,adj_one,one_smul]
    simpa using hp
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp
    ((surface_smooth (E := E)).continuousAt.norm.eventually (gt_mem_nhds ho))
  obtain ⟨M,hM⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv le_rfl)
  have ht : Tendsto (fun s : ℝ => ‖s‖*M) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto _ (𝓝 (0:ℝ)) _).norm.mul_const M
  filter_upwards [ht.eventually_lt_const hd] with t ht'
  intro y
  apply le_of_lt
  apply hb
  rw [mem_ball,dist_eq_norm,strain,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact (norm_smul t _).trans_lt ((mul_le_mul_of_nonneg_left (hM y) (norm_nonneg t)).trans_lt ht')

omit [Nontrivial E] in
theorem flux_bound (h : Polar μ ν) (hc : ContDiff ℝ 1 X) (hs : tsupport X ⊆ ball x r)
    {t δ : ℝ} (bound : ∀ y, ‖cof (fderiv ℝ X y) t‖ ≤ 1+δ)
    {f : E → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    -(∫ y, ⟪f (flow X t y) • X y,cof (fderiv ℝ X y) t (ν y)⟫ ∂μ) ≤
      (1+δ)*(∫ y in closedBall x r, ‖X y‖ ∂μ) := by
  let g := fun y => ⟪f (flow X t y) • X y,cof (fderiv ℝ X y) t (ν y)⟫
  have ho (y : E) (hy : y ∉ closedBall x r) : g y = 0 := by
    have hz : X y = 0 := by by_contra hn; exact hy (ball_subset_closedBall (hs (subset_tsupport _ hn)))
    simp [g,hz]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho,← integral_const_mul]
  refine le_trans (neg_le_abs _) ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((hc.continuous.norm.continuousOn.integrableOn_compact
    (isCompact_closedBall x r)).const_mul (1+δ))
  filter_upwards [ae_restrict_of_ae h.unit] with y hy
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,mul_comm (1+δ)]
  exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (hf _))
    (((cof (fderiv ℝ X y) t).le_opNorm (ν y)).trans (by rw [hy,mul_one]; exact bound y))
    (norm_nonneg _) (norm_nonneg _)

set_option maxHeartbeats 700000 in
theorem volume_cost (h : Represents dx A F μ ν) (ho : IsOpen A) (ha : closedBall x r ⊆ A)
    (hc : ContDiff ℝ 1 X) (hs : tsupport X ⊆ ball x r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      dx.real (F ∆ (flow X t '' F)) ≤ t*((∫ y in closedBall x r, ‖X y‖ ∂μ)+ε) := by
  let J := ∫ y in closedBall x r, ‖X y‖ ∂μ
  have hj : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  let δ := ε/(J+1)
  have hd : 0 < δ := by unfold δ; positivity
  have le : (1+δ)*J ≤ J+ε := by
    have hδ : δ*(J+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have cs : HasCompactSupport X := (isCompact_closedBall x r).of_isClosed_subset
    (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
  obtain ⟨d,hp,inc⟩ := Metric.mem_nhds_iff.mp
    ((motion_small hc cs).and (cof_small hc cs hd))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with t ht ht'
  have hp' := mem_Ioi.mp ht
  have sub (s : ℝ) (h₀ : s ∈ Icc (0:ℝ) t) : s ∈ ball (0:ℝ) d := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg h₀.1]
    exact h₀.2.trans_lt (mem_Iio.mp ht')
  obtain ⟨a⟩ := (inc (sub t ⟨hp'.le,le_rfl⟩)).1
  have hm : MeasurableSet (flow X t '' F) := by
    rw [← a.eq]
    exact a.e.isClosedEmbedding.measurableEmbedding.measurableSet_image' h.measurableSet
  have hi : Function.Injective (flow X t) := a.eq ▸ a.e.injective
  apply variation_of_tests h.measurableSet hm (subset_closure.trans ((local_change hi).trans hs))
  intro f cp cf bf
  let dV := fun s => -(∫ y, ⟪f (flow X s y) • X y,cof (fderiv ℝ X y) s (ν y)⟫ ∂μ)
  have diff (s : ℝ) (hst : s ∈ Icc (0:ℝ) t) : HasDerivAt (Motion.testVol dx F X f) (dV s) s :=
    Motion.test_deriv h ho hs ha cp cf
      (Eventually.mono (isOpen_ball.mem_nhds (sub s hst)) fun _ hu => (inc hu).1)
  obtain ⟨s,hst,eq⟩ := exists_hasDerivAt_eq_slope (Motion.testVol dx F X f) dV hp'
    (fun s hh => (diff s hh).continuousAt.continuousWithinAt)
    (fun s hh => diff s (Ioo_subset_Icc_self hh))
  have b : dV s ≤ J+ε := (flux_bound h.toPolar hc hs
    (inc (sub s (Ioo_subset_Icc_self hst))).2 bf).trans le
  rw [eq,sub_zero,div_le_iff₀' hp'] at b
  have id : flow X 0 = _root_.id := by ext y; simp [flow]
  simpa only [Motion.testVol,id,image_id] using b


/-- Small C¹ deformations of the original measurable set.
No assumption of rectifiability or of a smooth boundary is used. -/
theorem transport_of_green (h : Represents dx A F μ ν) (ho : IsOpen A) :
    Transport dx A F μ ν := by
  intro x r _ ha X hc hs
  have cs : HasCompactSupport X := (isCompact_closedBall x r).of_isClosed_subset
    (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
  obtain ⟨hi,hd⟩ := area_rate h.toPolar hc hs
  refine ⟨hi,areaPath μ ν X x r,area_init h.toPolar,hd,?_,
    fun _ he => volume_cost h ho ha hc hs he⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (motion_small hc cs)] with t ht
  obtain ⟨a⟩ := ht
  exact ⟨a.eq ▸ a.e.injective,a.represented h ho hs ha⟩

end Maggi.Water
