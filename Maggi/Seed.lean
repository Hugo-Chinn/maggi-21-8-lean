import Maggi.Flow

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsLocallyFiniteMeasure μ] {x z : E} {r c t : ℝ} {m : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scale_kernel (ht : 0 < t) (y : E) :
    cutoff t (shift x r z y)^2 = t^4 * weight 0 (pos z (r*t) y) := by
  have eq : shift x r z y = t • pos z (r*t) y := by
    rw [shift,pos,pos,pos,← smul_sub,show y-x-(z-x) = y-z by abel,smul_smul,
      mul_inv_rev,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
  rw [eq,cutoff,weight,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  have heq : t^2/4-(t*‖pos z (r*t) y‖)^2 = t^2 * (1/4-‖pos z (r*t) y‖^2) := by ring
  have hm := mul_max_of_nonneg (1/4-‖pos z (r*t) y‖^2) 0 (sq_nonneg t)
  rw [mul_zero] at hm
  rw [heq,← hm]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_zero {s : ℝ} (hs : 0 < s) (y : E) (hy : y ∉ closedBall z s) :
    weight 0 (pos z s y) = 0 := by
  have hp : 1 ≤ ‖pos z s y‖ := by
    rw [pos,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),← dist_eq_norm,
      le_inv_mul_iff₀ hs,mul_one]
    exact (not_le.mp (mt mem_closedBall.mpr hy)).le
  rw [weight,sub_zero,max_eq_right (by nlinarith : 1/4-‖pos z s y‖^2 ≤ 0)]
  norm_num

def weighted (μ : Measure E) (z : E) (s : ℝ) (f : E → ℝ) :=
  ∫ y in closedBall z s, f y * weight 0 (pos z s y) ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure μ] in
theorem scale_integral (f : E → ℝ) (hr : 0 < r) (ht : 0 < t) (ht' : t < 1/2)
    (hz : dist z x < r/2) :
    c/r^m * raw μ (closedBall x r) (shift x r z) f t / t^(m+4) =
      c/(r*t)^m * weighted μ z (r*t) f := by
  have inc : closedBall z (r*t) ⊆ closedBall x r := by
    intro y hy
    apply mem_closedBall.mpr
    nlinarith [dist_triangle y z x,mem_closedBall.mp hy]
  have he : raw μ (closedBall x r) (shift x r z) f t = t^4 * weighted μ z (r*t) f := by
    unfold raw weighted
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x r)
      (fun y hy => by rw [scale_kernel ht, weight_zero (mul_pos hr ht) y
        (fun h => hy (inc h)),mul_zero,mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall z (r*t))
      (fun y hy => by rw [weight_zero (mul_pos hr ht) y hy,mul_zero]),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [scale_kernel ht]
    ring
  rw [he,mul_pow,pow_add]
  field_simp
  ring

/-- An infinitesimal mass limit for the scalar kernel implies the same
limit against every continuous function. -/
theorem weighted_limit (hc : 0 < c)
    (hl : Tendsto (fun s : ℝ => c/s^m * mass μ z s 0) (𝓝[>] 0) (𝓝 1))
    {f : E → ℝ} (hf : Continuous f) :
    Tendsto (fun s : ℝ => c/s^m * weighted μ z s f) (𝓝[>] 0) (𝓝 (f z)) := by
  have zero : Tendsto (fun s : ℝ => c/s^m * weighted μ z s f -
      f z*(c/s^m*mass μ z s 0)) (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) (ε/3) (by positivity)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
      hl.eventually_lt_const (by norm_num : (1:ℝ) < 2)] with s hs hsδ hm
    have hsp := mem_Ioi.mp hs
    let k := fun y => weight 0 (pos z s y)
    have hi (g : E → ℝ) (hg : Continuous g) :
        IntegrableOn (fun y => g y * k y) (closedBall z s) μ :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
        (by unfold k weight pos; fun_prop)
    have bound : |weighted μ z s f - f z*mass μ z s 0| ≤ ε/3 * mass μ z s 0 := by
      rw [weighted,mass,← integral_const_mul,← integral_const_mul,
        ← integral_sub (hi f hf) (hi (fun _ => f z) continuous_const),← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae (Integrable.norm (Integrable.sub (hi f hf)
        (hi (fun _ => f z) continuous_const))) (hi (fun _ => ε/3) continuous_const) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      have he := hd ((mem_closedBall.mp hy).trans_lt (mem_Iio.mp hsδ))
      have hk : 0 ≤ k y := sq_nonneg _
      rw [Real.dist_eq] at he
      rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_right he.le hk
    rw [Real.dist_0_eq_abs,mul_left_comm (f z),← mul_sub,abs_mul,abs_of_pos (by positivity)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity))
    linarith only [mul_lt_mul_of_pos_left hm hε,hε]
  simpa using zero.add (hl.const_mul (f z))

theorem seed_of_mass (hc : 0 < c) (hr : 0 < r)
    (hl : ∀ᵐ z ∂μ, dist z x < r/2 →
      Tendsto (fun s : ℝ => c/s^m * mass μ z s 0) (𝓝[>] 0) (𝓝 1)) :
    Seed μ m x r (c/r^m) := by
  filter_upwards [hl] with z hz
  intro hd f hf
  have ht : Tendsto (fun t : ℝ => r*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id.const_mul r) : Tendsto _ _ (𝓝 (r*(0:ℝ)))),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hr (mem_Ioi.mp ht)
  apply ((weighted_limit hc (hz hd) hf).comp ht).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
  exact (scale_integral f hr (mem_Ioi.mp ht) (mem_Iio.mp ht') hd).symm

end Maggi.Water
