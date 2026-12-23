import Maggi.Polar

open Filter Metric Set MeasureTheory
open scoped Topology ENNReal

noncomputable section
namespace Maggi

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [InnerProductSpace ℝ E]

def openAvg (μ : Measure E) (ν : E → E) (x : E) (r : ℝ) :=
  ⨍ y in ball x r, ν y ∂μ

/-- Support and unit limiting polar, formulated with open balls. -/
def reducedBoundary (μ : Measure E) (ν : E → E) : Set E :=
  {x | (∀ r : ℝ, 0 < r → μ (ball x r) ≠ 0) ∧
    ∃ v, ‖v‖ = 1 ∧ Tendsto (openAvg μ ν x) (𝓝[>] (0:ℝ)) (𝓝 v)}

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
private theorem exchange {f g : ℝ → E} {u : E} (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 u))
    (approx : ∀ r : ℝ, 0 < r → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 r) ∧
      Tendsto (f ∘ a) atTop (𝓝 (g r))) : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b,hb,hclose⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp hf _ (half_pos hε))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (mem_Ioi.mp hb))] with r hr hr'
  obtain ⟨a,ha,ha'⟩ := approx r (mem_Ioi.mp hr)
  have hc : g r ∈ closedBall u (ε/2) := by
    apply isClosed_closedBall.mem_of_tendsto ha'
    filter_upwards [ha.eventually (Ioo_mem_nhds (mem_Ioi.mp hr) (mem_Iio.mp hr'))] with i hi
    exact mem_closedBall.mpr (le_of_lt (hclose hi))
  exact (mem_closedBall.mp hc).trans_lt (half_lt_self hε)

variable {μ : Measure E} {ν : E → E}

private theorem average_limit {s : ℕ → Set E} {t : Set E} (h₀ : μ t ≠ 0) (hfin : μ t ≠ ⊤)
    (hm : Tendsto (μ ∘ s) atTop (𝓝 (μ t)))
    (hi : Tendsto (fun i => ∫ y in s i, ν y ∂μ) atTop (𝓝 (∫ y in t, ν y ∂μ))) :
    Tendsto (fun i => ⨍ y in s i, ν y ∂μ) atTop (𝓝 (⨍ y in t, ν y ∂μ)) := by
  simp only [setAverage_eq,measureReal_def]
  exact (((ENNReal.tendsto_toReal hfin).comp hm).inv₀
    (ENNReal.toReal_pos h₀ hfin).ne').smul hi

variable [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure μ]

/-- No assumption that spheres are null for the perimeter measure. -/
theorem Polar.ball_limits (p : Polar μ ν) {x u : E}
    (supp : ∀ r : ℝ, 0 < r → μ (ball x r) ≠ 0) :
    Tendsto (avg μ ν x) (𝓝[>] (0:ℝ)) (𝓝 u) ↔
      Tendsto (openAvg μ ν x) (𝓝[>] (0:ℝ)) (𝓝 u) := by
  constructor
  · intro h
    apply exchange h
    intro r hr
    obtain ⟨a,ha,ha',ht⟩ := exists_seq_strictMono_tendsto r
    let s := fun i => closedBall x (a i)
    have hmono : Monotone s := fun _ _ h => closedBall_subset_closedBall (ha.monotone h)
    have eq : ⋃ i, s i = ball x r := by
      ext y
      rw [mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        exact closedBall_subset_ball (ha' i) hi
      · intro hy
        obtain ⟨i,hi⟩ := (ht.eventually_const_lt (mem_ball.mp hy)).exists
        exact ⟨i,mem_closedBall.mpr hi.le⟩
    refine ⟨a,ht,average_limit (s := s) (supp r hr) measure_ball_lt_top.ne ?_ ?_⟩
    · rw [← eq]
      exact tendsto_measure_iUnion_atTop hmono
    · rw [← eq]
      exact tendsto_setIntegral_of_monotone (fun _ => measurableSet_closedBall) hmono
        (p.integrable (by rw [eq]; exact measure_ball_lt_top.ne))
  · intro h
    apply exchange h
    intro r hr
    obtain ⟨a,ha,ha',ht⟩ := exists_seq_strictAnti_tendsto r
    let s := fun i => ball x (a i)
    have hanti : Antitone s := fun _ _ h => ball_subset_ball (ha.antitone h)
    have eq : ⋂ i, s i = closedBall x r := by
      ext y
      rw [mem_iInter]
      constructor
      · intro hy
        exact mem_closedBall.mpr (ge_of_tendsto ht
          (Eventually.of_forall fun i => (mem_ball.mp (hy i)).le))
      · exact fun hy i => closedBall_subset_ball (ha' i) hy
    have hz : μ (closedBall x r) ≠ 0 := fun he =>
      supp r hr (measure_mono_null ball_subset_closedBall he)
    refine ⟨a,ht,average_limit (s := s) hz measure_closedBall_lt_top.ne ?_ ?_⟩
    · rw [← eq]
      exact tendsto_measure_iInter_atTop (fun _ => measurableSet_ball.nullMeasurableSet) hanti
        ⟨0,measure_ball_lt_top.ne⟩
    · rw [← eq]
      exact tendsto_setIntegral_of_antitone (fun _ => measurableSet_ball) hanti
        ⟨0,p.integrable measure_ball_lt_top.ne⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure μ] in
theorem reduced_support {x : E} (h : x ∈ reduced (avg μ ν)) :
    ∀ r : ℝ, 0 < r → μ (ball x r) ≠ 0 := by
  obtain ⟨u,hu,hl⟩ := h
  have hs : ∀ r : ℝ, 0 < r → μ (ball x r) ≠ 0 := by
    intro r hr hz
    have h0 : Tendsto (avg μ ν x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht
      have hm := measure_mono_null (closedBall_subset_ball (mem_Iio.mp ht)) hz
      simp [avg, setAverage_eq, measureReal_def, hm]
    simp [tendsto_nhds_unique hl h0] at hu
  exact hs

theorem Polar.reduced_eq (p : Polar μ ν) : reducedBoundary μ ν = reduced (avg μ ν) := by
  ext x
  constructor
  · rintro ⟨hs,u,hu,hl⟩
    exact ⟨u,by rwa [dist_zero_right],(p.ball_limits hs).mpr hl⟩
  rintro ⟨u,hu,hl⟩
  have hs := reduced_support (μ := μ) (ν := ν) (x := x) ⟨u,hu,hl⟩
  exact ⟨hs,u,by rwa [dist_zero_right] at hu,(p.ball_limits hs).mp hl⟩

end Maggi
