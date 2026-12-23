import Maggi.WeakDiv
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ : Measure E}
  [dx.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ] {A F : Set E}
  {ν Y : E → E} {D : E → ℝ}

def moll (n : ℕ) : ContDiffBump (0:E) :=
  ⟨((n:ℝ)+1)⁻¹/2,((n:ℝ)+1)⁻¹,by positivity,half_lt_self (by positivity)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem moll_lim : Tendsto (fun n => (moll (E := E) n).rOut) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop

section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] {g : E → B}

omit [CompleteSpace B] in
theorem moll_support (b : ContDiffBump (0:E)) :
    tsupport (smoothen dx b g) ⊆ cthickening b.rOut (tsupport g) := by
  refine closure_minimal ?_ isClosed_cthickening
  intro y hy
  obtain ⟨a,ha,u,hu,rfl⟩ := support_convolution_subset _ hy
  rw [ContDiffBump.support_normed_eq] at ha
  exact mem_cthickening_of_dist_le _ u _ _ (subset_tsupport _ hu) (by
    simpa [mem_ball] using (mem_ball.mp ha).le)

theorem moll_bound (dx : Measure E) [dx.IsAddHaarMeasure] (hc : Continuous g)
    (hs : HasCompactSupport g) (μ : Measure E) [IsLocallyFiniteMeasure μ] :
    ∃ B₀ : E → ℝ, Integrable B₀ μ ∧ ∀ᶠ n in atTop, ∀ y, ‖smoothen dx (moll n) g y‖ ≤ B₀ y := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc
  let K := cthickening 1 (tsupport g)
  have hk : IsCompact K := hs.isCompact.cthickening
  refine ⟨K.indicator (fun _ => 3*M), (integrable_indicator_iff hk.measurableSet).mpr
    (integrableOn_const.mpr (.inr hk.measure_lt_top)),?_⟩
  filter_upwards [(moll_lim (E := E)).eventually_lt_const one_pos] with n hn
  intro y
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
    have hh : dist (smoothen dx (moll n) g y) (g y) ≤ 2*M :=
      ContDiffBump.dist_normed_convolution_le hc.aestronglyMeasurable (fun z _ => by
        rw [dist_eq_norm]
        linarith [norm_sub_le (g z) (g y),hM z,hM y])
    linarith [dist_triangle (smoothen dx (moll n) g y) (g y) 0,dist_zero_right (g y),
      dist_zero_right (smoothen dx (moll n) g y),hM y]
  rw [indicator_of_not_mem hy]
  have h0 : smoothen dx (moll n) g y = 0 := by
    by_contra h
    exact hy (cthickening_mono hn.le _ (moll_support _ (subset_tsupport _ h)))
  simp [h0]

omit [CompleteSpace B] in
theorem moll_cont (b : ContDiffBump (0:E)) (hc : Continuous g) :
    Continuous (smoothen dx b g) := by
  rw [smoothen,← convolution_flip]
  exact b.hasCompactSupport_normed.continuous_convolution_right _ hc.locallyIntegrable
    (b.contDiff_normed (n := 1)).continuous

end

set_option maxHeartbeats 700000 in
theorem weak_green (h : Represents dx A F μ ν) (ho : IsOpen A)
    (cy : Continuous Y) (cd : Continuous D) (sy : HasCompactSupport Y)
    (sd : HasCompactSupport D) (inc : tsupport Y ⊆ A) (w : WeakDiv dx Y D) :
    (∫ x in F, D x ∂dx) = ∫ x, ⟪Y x,ν x⟫ ∂μ := by
  obtain ⟨d,hd,sub⟩ := sy.isCompact.exists_cthickening_subset_open ho inc
  obtain ⟨M,hi,hM⟩ := moll_bound dx cd sd (dx.restrict F)
  obtain ⟨N,hj,hN⟩ := moll_bound dx cy sy μ
  have l : Tendsto (fun n => ∫ x in F, smoothen dx (moll n) D x ∂dx)
      atTop (𝓝 (∫ x in F, D x ∂dx)) := by
    refine tendsto_integral_filter_of_dominated_convergence M
      (Eventually.of_forall fun _ => (moll_cont _ cd).aestronglyMeasurable)
      (hM.mono fun _ hn => Eventually.of_forall hn) hi ?_
    exact Eventually.of_forall fun _ =>
      ContDiffBump.convolution_tendsto_right_of_continuous moll_lim cd _
  have r : Tendsto (fun n => ∫ x, ⟪smoothen dx (moll n) Y x,ν x⟫ ∂μ)
      atTop (𝓝 (∫ x, ⟪Y x,ν x⟫ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence N
      (Eventually.of_forall fun _ => (moll_cont _ cy).aestronglyMeasurable.inner h.measurable)
      ?_ hj ?_
    · filter_upwards [hN] with n hn
      filter_upwards [h.unit] with y hy
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hy,mul_one]; exact hn y)
    exact Eventually.of_forall fun x =>
      (ContDiffBump.convolution_tendsto_right_of_continuous (μ := dx) moll_lim cy x).inner
        (𝕜 := ℝ) tendsto_const_nhds
  apply tendsto_nhds_unique_of_eventuallyEq l r
  filter_upwards [(moll_lim (E := E)).eventually_lt_const hd] with n hn
  have hs := (moll_support (dx := dx) (g := Y) (moll n)).trans (cthickening_mono hn.le _)
  have hh := h.gaussGreen _ (smoothen_c1 _ cy)
    (sy.isCompact.cthickening.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans sub)
  simp_rw [← w.mollify cy]
  exact hh

end Maggi.Water
