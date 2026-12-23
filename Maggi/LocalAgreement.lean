import Maggi.SupPerimeter
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ σ : Measure E} [dx.IsAddHaarMeasure]
  [IsFiniteMeasure μ] [IsFiniteMeasure σ] {F A U V : Set E} {x : E}
  {ν η : E → E} {r Λ r₀ : ℝ} {m : ℕ}

theorem cutoff_flux (p : Polar μ ν) (w : E) {a : ℕ → E → ℝ}
    (ca : ∀ n, ContDiff ℝ 1 (a n)) (ba : ∀ n y, a n y ∈ Icc (0:ℝ) 1)
    (ha : ∀ y ∈ ball x r, ∀ᶠ n in atTop, a n y = 1)
    (za : ∀ n y, y ∉ ball x r → a n y = 0) :
    Tendsto (fun n => ∫ y, ⟪a n y • w,ν y⟫ ∂μ) atTop
      (𝓝 ⟪w,∫ y in ball x r, ν y ∂μ⟫) := by
  rw [← integral_inner (p.integrable measure_ball_lt_top.ne),← integral_indicator measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖w‖)
    (fun n => ((ca n).continuous.smul continuous_const).aestronglyMeasurable.inner p.measurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [p.unit] with y hy
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hy,mul_one,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ba n y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (ba n y).2
  filter_upwards with y
  apply tendsto_const_nhds.congr'
  by_cases hy : y ∈ ball x r
  · filter_upwards [ha y hy] with n hn
    simp [hn,hy]
  filter_upwards with n
  simp [hy,za n y hy]

theorem open_avg_eq (p : Represents dx U F μ ν) (q : Represents dx V F σ η)
    (hu : closedBall x r ⊆ U) (hv : closedBall x r ⊆ V) :
    openAvg μ ν x r = openAvg σ η x r := by
  have hm : μ (ball x r) = σ (ball x r) := by
    rw [← supPerimeter_eq p isOpen_ball (ball_subset_closedBall.trans hu) (measure_ne_top _ _),
      ← supPerimeter_eq q isOpen_ball (ball_subset_closedBall.trans hv) (measure_ne_top _ _)]
  unfold openAvg
  rw [setAverage_eq,setAverage_eq,measureReal_def,measureReal_def,hm]
  congr 1
  apply ext_inner_left ℝ
  intro w
  let d := fun n => (moll (E := E) n).rOut
  have sub (n) : closedBall x (r-d n) ⊆ ball x r :=
    closedBall_subset_ball (sub_lt_self r (moll n).rOut_pos)
  choose a ca ba oa za using fun n => compact_cutoff (isCompact_closedBall x (r-d n))
    isOpen_ball (sub n)
  have ha (y) (hy : y ∈ ball x r) : ∀ᶠ n in atTop, a n y = 1 := by
    filter_upwards [(moll_lim (E := E)).eventually_lt_const (sub_pos.mpr (mem_ball.mp hy))]
      with n hn
    exact oa n y (mem_closedBall.mpr (by unfold d; linarith))
  have eq (n : ℕ) : (∫ y, ⟪a n y • w,ν y⟫ ∂μ) = ∫ y, ⟪a n y • w,η y⟫ ∂σ := by
    let X := fun y => a n y • w
    have sc : tsupport X ⊆ closedBall x r := by
      apply closure_minimal _ isClosed_closedBall
      intro y hy
      exact ball_subset_closedBall (by by_contra hn; exact hy (by simp [X,za n y hn]))
    have hc : ContDiff ℝ 1 X := (ca n).smul contDiff_const
    have hs : HasCompactSupport X := (isCompact_closedBall x r).of_isClosed_subset
      (isClosed_tsupport _) sc
    exact (p.gaussGreen X hc hs (sc.trans hu)).symm.trans (q.gaussGreen X hc hs (sc.trans hv))
  exact tendsto_nhds_unique ((cutoff_flux p.toPolar w ca ba ha za).congr'
    (Eventually.of_forall eq)) (cutoff_flux q.toPolar w ca ba ha za)


/-- A ball has a canonical polar average whenever it fits in a patch of finite perimeter.
Only sufficiently small radii enter the definition of the reduced boundary. -/
def hasAverage (dx : Measure E) (F : Set E) (x : E) (r : ℝ) (v : E) : Prop :=
  ∃ (U : Set E) (μ : Measure E) (ν : E → E), IsFiniteMeasure μ ∧
    Represents dx U F μ ν ∧ closedBall x r ⊆ U ∧ openAvg μ ν x r = v

open Classical in
def localAvg (dx : Measure E) (F : Set E) (x : E) (r : ℝ) : E :=
  if h : ∃ v, hasAverage dx F x r v then h.choose else 0

def supReduced (dx : Measure E) (F : Set E) := reduced (localAvg dx F)

open Classical in
def supNormal (dx : Measure E) (F : Set E) (x : E) :=
  if h : x ∈ reduced (localAvg dx F) then Classical.choose h else 0

theorem avg_germ (p : Represents dx U F μ ν) (hu : U ∈ 𝓝 x) :
    localAvg dx F x =ᶠ[𝓝[>] (0:ℝ)] openAvg μ ν x := by
  obtain ⟨b,hb,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with r hr
  have k := (closedBall_subset_closedBall (mem_Iio.mp hr).le).trans sub
  have h : ∃ v, hasAverage dx F x r v := ⟨_,U,μ,ν,inferInstance,p,k,rfl⟩
  rw [localAvg,dif_pos h]
  obtain ⟨V,σ,η,hσ,q,s,e⟩ := h.choose_spec
  exact e.symm.trans (open_avg_eq q p s k)

theorem reduced_iff_local (p : Represents dx U F μ ν) (hu : U ∈ 𝓝 x) :
    x ∈ supReduced dx F ↔ x ∈ reducedBoundary μ ν := by
  have e := avg_germ p hu
  constructor
  · rintro ⟨v,hv,ht⟩
    rw [dist_zero_right] at hv
    have lim := ht.congr' e
    refine ⟨?_,v,hv,lim⟩
    intro r hr hz
    have h0 : Tendsto (openAvg μ ν x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t h
      have zero := measure_mono_null (ball_subset_ball (mem_Iio.mp h).le) hz
      simp [openAvg,setAverage_eq,measureReal_def,zero]
    simp [tendsto_nhds_unique lim h0] at hv
  rintro ⟨_,v,hv,ht⟩
  exact ⟨v,by rwa [dist_zero_right],ht.congr' e.symm⟩

theorem normal_local (p : Represents dx U F μ ν) (hu : U ∈ 𝓝 x)
    (hx : x ∈ supReduced dx F) : supNormal dx F x = normal μ ν x := by
  have h := (reduced_iff_local p hu).mp hx
  have hr := h
  rw [p.toPolar.reduced_eq] at hr
  have h' : x ∈ reduced (localAvg dx F) := hx
  rw [supNormal,dif_pos h']
  exact tendsto_nhds_unique ((Classical.choose_spec h').2.congr' (avg_germ p hu))
    ((p.toPolar.ball_limits h.1).mp (normal_spec hr).2)

end Maggi.Water
