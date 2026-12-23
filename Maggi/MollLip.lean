import Maggi.Repair
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ σ : Measure E}
  [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure σ] [dx.IsAddHaarMeasure]
  {K A F G H : Set E} {ν η X : E → E} {C : ℝ}

variable {φ : E → ℝ} {L r : ℝ} {x : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem outside_lip (hl : 0 < L) (hs : tsupport φ ⊆ ball x r)
    (lip : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, |φ y-φ z| ≤ L*dist y z) :
    ∀ y z, |φ y-φ z| ≤ L*dist y z := by
  have zero (y) (hy : y ∉ ball x r) : φ y = 0 := by
    by_contra hn
    exact hy (hs (subset_tsupport _ hn))
  have one (y z) (hy : y ∈ ball x r) (hz : z ∉ ball x r) : |φ y-φ z| ≤ L*dist y z := by
    let f := fun t : ℝ => y + t • (z-y)
    have hc : Continuous (fun t => dist (f t) x) := by unfold f; fun_prop
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show r ∈ Icc (dist (f 0) x) (dist (f 1) x) by
        simpa [f] using And.intro (mem_ball.mp hy).le (not_lt.mp (mt mem_ball.mpr hz)))
    change dist (f t) x = r at he
    rw [zero z hz,← zero (f t) (by simp [mem_ball,he])]
    refine (lip _ (ball_subset_closedBall hy) _ (mem_closedBall.mpr he.le)).trans
      (mul_le_mul_of_nonneg_left ?_ hl.le)
    rw [dist_comm y (f t),dist_eq_norm,show f t - y = t • (z-y) by simp [f],
      norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,dist_comm,dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  intro y z
  by_cases hy : y ∈ ball x r
  · by_cases hz : z ∈ ball x r
    · exact lip _ (ball_subset_closedBall hy) _ (ball_subset_closedBall hz)
    exact one _ _ hy hz
  by_cases hz : z ∈ ball x r
  · rw [abs_sub_comm,dist_comm]; exact one _ _ hz hy
  rw [zero _ hy,zero _ hz,sub_zero,abs_zero]
  positivity

open ContinuousLinearMap
theorem moll_lip (dx : Measure E) [dx.IsAddHaarMeasure] (b : ContDiffBump (0:E))
    (hl : 0 < L) (hc : Continuous φ) (lip : ∀ y z, |φ y-φ z| ≤ L*dist y z) :
    ContDiff ℝ 1 (smoothen dx b φ) ∧
    (∀ y, |smoothen dx b φ y - φ y| ≤ L*b.rOut) ∧
    ∀ y, ‖fderiv ℝ (smoothen dx b φ) y‖ ≤ L := by
  have cg := (b.contDiff_normed (μ := dx) (n := 1)).continuous
  refine ⟨?_,?_,?_⟩
  · rw [smoothen,← convolution_flip]
    exact b.hasCompactSupport_normed.contDiff_convolution_right _ hc.locallyIntegrable
      (b.contDiff_normed (n := 1))
  · intro y
    rw [← Real.dist_eq]
    refine ContDiffBump.dist_normed_convolution_le hc.aestronglyMeasurable ?_
    intro z hz
    rw [Real.dist_eq]
    exact (lip z y).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le hl.le)
  intro y
  apply norm_fderiv_le_of_lip' ℝ hl.le
  filter_upwards with z
  have hi := b.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ (E := ℝ)) (cg.locallyIntegrable (μ := dx)) hc
  rw [smoothen,convolution_def,convolution_def,← integral_sub (hi z) (hi y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have eq : L * ‖z-y‖ = ∫ t, b.normed dx t * (L*‖z-y‖) ∂dx := by
    rw [integral_mul_const,b.integral_normed,one_mul]
  refine le_trans ?_ eq.ge
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((cg.integrable_of_hasCompactSupport b.hasCompactSupport_normed).mul_const _)
  filter_upwards with t
  change ‖b.normed dx t * φ (z-t) - b.normed dx t * φ (y-t)‖ ≤ _
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (b.nonneg_normed _)]
  apply mul_le_mul_of_nonneg_left _ (b.nonneg_normed _)
  simpa [dist_eq_norm] using lip (z-t) (y-t)

end Maggi.Water
