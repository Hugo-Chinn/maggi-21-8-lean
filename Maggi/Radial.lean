import Maggi.Mean
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem deriv_pos_square (s : ℝ) :
    HasDerivAt (fun u : ℝ => max u 0 ^ 2) (2*max s 0) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    simp [max_eq_right (mem_Iio.mp hu).le]
  · subst s
    rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({0}ᶜ : Set ℝ)) (tendsto_id : Tendsto _ (𝓝 (0:ℝ)) _)).max
        (tendsto_const_nhds (x := (0:ℝ))))
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    rcases le_total t 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h,smul_eq_mul]
      field_simp; ring
  rw [max_eq_left h.le]
  have hd : HasDerivAt (fun u : ℝ => u^2) (2*s) s := by
    simpa using (hasDerivAt_id' s).pow 2
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with u hu
  simp only [max_eq_left (mem_Ioi.mp hu).le]

def cutoff (t : ℝ) (u : E) := max (t^2/4-‖u‖^2) 0

omit [InnerProductSpace ℝ E] in
theorem deriv_cutoff (u : E) (t : ℝ) :
    HasDerivAt (fun s => cutoff s u ^ 2) (t*cutoff t u) t := by
  have h := (((hasDerivAt_id' t).pow 2).div_const 4).sub_const (‖u‖^2)
  convert (deriv_pos_square _).comp t h using 1
  unfold cutoff
  norm_num
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [IsLocallyFiniteMeasure μ]
  {D : Set E} {u : E → E} {f : E → ℝ}

def raw (μ : Measure E) (D : Set E) (u : E → E) (f : E → ℝ) (t : ℝ) :=
  ∫ y in D, f y * cutoff t (u y)^2 ∂μ

def rate (μ : Measure E) (D : Set E) (u : E → E) (f : E → ℝ) (t : ℝ) :=
  ∫ y in D, f y * (t * cutoff t (u y)) ∂μ

theorem raw_deriv (hD : IsCompact D) (hu : Continuous u) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (raw μ D u f) (rate μ D u f t) t := by
  let F := fun s y => f y * cutoff s (u y)^2
  let G := fun s y => f y * (s * cutoff s (u y))
  have hc : Continuous (Function.uncurry G) := by unfold G Function.uncurry cutoff; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod hD).exists_bound_of_continuousOn hc.continuousOn
  have hi : IntegrableOn (F t) D μ := ContinuousOn.integrableOn_compact hD
    (by unfold F cutoff; fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) one_pos ?_ hi ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun s => (by unfold F cutoff; fun_prop : Continuous (F s)).aestronglyMeasurable
  · exact (by unfold G cutoff; fun_prop : Continuous (G t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
    exact fun s hs => hC (s,y) ⟨ball_subset_closedBall hs,hy⟩
  · exact integrableOn_const.mpr (.inr hD.measure_lt_top)
  · exact Eventually.of_forall fun y s _ => (deriv_cutoff (u y) s).const_mul (f y)

set_option maxHeartbeats 500000 in
theorem normalize_deriv {G : ℝ → ℝ} {t g α : ℝ} {k : ℕ}
    (ht : 0 < t) (hd : HasDerivAt G g t) :
    HasDerivAt (fun s => α * G s / s^k)
      ((α*(t*g-(k:ℝ)*G t))/t^(k+1)) t := by
  convert (hd.const_mul α).div ((hasDerivAt_id' t).pow k) (pow_pos ht k).ne' using 1
  cases k with
  | zero => simp; field_simp; ring
  | succ k =>
    simp only [Nat.succ_sub_one,pow_succ]
    field_simp
    ring

/-- Integrate the radial first variation inequality. Only the limiting
value as the radius goes to zero enters at the lower endpoint. -/
theorem mean_of_rate {k : ℕ} {α err b : ℝ}
    (hD : IsCompact D) (hu : Continuous u) (hf : Continuous f)
    (seed : Tendsto (fun t => α * raw μ D u f t / t^k) (𝓝[>] (0:ℝ)) (𝓝 b))
    (first : ∀ t : ℝ, 0 < t → t < 1 →
      α*((k:ℝ)*raw μ D u f t - t*rate μ D u f t) ≤ err*t^(k+1)) :
    b ≤ α * raw μ D u f 1 + err := by
  let G := fun s => α * raw μ D u f s / s^k + err*s
  have diff (s : ℝ) (hs : 0 < s) :
      HasDerivAt G (α*(s*rate μ D u f s - (k:ℝ)*raw μ D u f s)/s^(k+1) + err) s :=
    (normalize_deriv hs (raw_deriv hD hu hf s)).add (by simpa using (hasDerivAt_id' s).const_mul err)
  have mono : MonotoneOn G (Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun s hs => (diff s hs.1).continuousAt.continuousWithinAt
    · exact fun s hs => (diff s (interior_subset hs).1).differentiableAt.differentiableWithinAt
    intro s hs
    rw [interior_Ioc] at hs
    rw [(diff s hs.1).deriv,← neg_le_iff_add_nonneg',← neg_div,div_le_iff₀ (pow_pos hs.1 _)]
    linarith only [first s hs.1 hs.2]
  have ht : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa [G] using seed.add ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id : Tendsto _ (𝓝 (0:ℝ)) _)).const_mul err)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with s hs hs'
  simpa [G] using mono (show s ∈ Ioc (0:ℝ) 1 from ⟨hs,(mem_Iio.mp hs').le⟩)
    ⟨zero_lt_one,le_rfl⟩ (mem_Iio.mp hs').le

end Maggi.Water
