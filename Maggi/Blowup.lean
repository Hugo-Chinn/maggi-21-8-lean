import Maggi.Pairs

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure] [Nontrivial E]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

set_option maxHeartbeats 1200000 in
/-- A pair-counting proof of half-space blow-up, avoiding subsequences.
At two points in the wrong order, there are many pairs with positive
displacement along w. The directional translation estimate forbids this. -/
theorem tangent_of_translate (h : Minimizer dx A F μ ν Λ r₀)
    (dim : Module.finrank ℝ E = m+1) (hm : 0 < m) (c : Cuts dx A F μ m)
    (tr : Translate dx A F μ ν) : TangentLaw μ ν A F := by
  obtain ⟨D,hD,lower⟩ := closure_volume h hm dim c
  intro x hx w hw lim d hd
  have hxF := h.boundary hx ⟨w,by rwa [dist_zero_right],lim⟩
  rw [frontier_eq_closure_inter_closure] at hxF
  obtain ⟨b,hb,hbA⟩ := Metric.mem_nhds_iff.mp (h.openA.mem_nhds hx)
  let k := min 1 (d/4)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨U,upper⟩ := h.toRepresents.upper dim (h.openA.mem_nhds hx) hw lim
  have zoom : Tendsto (fun r : ℝ => 8*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        ((tendsto_id : Tendsto _ (𝓝 (0:ℝ)) _).const_mul 8))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos (by norm_num) (mem_Ioi.mp hr)
  let B := (4:ℝ)^(m+1)*dx.real (ball (0:E) 1)*(16/d)*(U*8^m)
  have small : Tendsto (fun r => B*(1-⟪w,avg μ ν x (8*r)⟫)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [real_inner_self_eq_norm_sq,hw,Function.comp_def] using
      (((tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x := w)).inner (𝕜 := ℝ) (lim.comp zoom))).const_mul B)
  filter_upwards [self_mem_nhdsWithin,zoom.eventually upper,
    (tendsto_nhdsWithin_iff.mp zoom).1.eventually_lt_const hb,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.hr),
    small.eventually_lt_const (show 0 < (D*k^(m+1))^2 by positivity)]
    with r hr hu hb' hr₀ ht
  have hp := mem_Ioi.mp hr
  have ha := (closedBall_subset_ball hb').trans hbA
  have hs := mul_le_of_le_one_left hp.le (min_le_left 1 (d/4))
  have hs' : k*r ≤ d*r/4 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (d/4)) hp.le
    unfold k
    linarith
  have low (G : Set E) (hg : G = F ∨ G = Fᶜ) (p : E) (hpx : p ∈ closedBall x r)
      (hpg : p ∈ closure G) : D*(k*r)^(m+1) ≤ dx.real (G ∩ ball p (k*r)) := by
    apply lower G hg p hpg _ (by positivity) (hs.trans_lt (mem_Iio.mp hr₀))
    intro y hy
    apply ha
    exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hy,mem_closedBall.mp hpx,dist_triangle y p x])
  have order (a b : E) (hax : a ∈ closedBall x r) (hbx : b ∈ closedBall x r)
      (hy : a ∈ closure Fᶜ) (hz : b ∈ closure F) : ⟪w,b-a⟫ ≤ d*r := by
    by_contra! bad
    have hh := (mul_le_mul (low _ (.inr rfl) a hax hy) (low _ (.inl rfl) b hbx hz)
      (by positivity) measureReal_nonneg).trans
      (wrong_order h.toRepresents tr hp ha hw hd hs hs' hax hbx bad)
    rw [volume_ball dx dim _ (by positivity),h.toPolar.ball_cost] at hh
    have hn : 0 ≤ 1-⟪w,avg μ ν x (8*r)⟫ := by
      exact sub_nonneg.mpr ((real_inner_le_norm _ _).trans (by rw [hw,one_mul]; exact h.toPolar.avg_norm _ _))
    apply not_le.mpr ht
    apply le_of_mul_le_mul_right _ (show 0 < (r^(m+1))^2 by positivity)
    calc
      _ = D*(k*r)^(m+1)*(D*(k*r)^(m+1)) := by rw [mul_pow k]; ring
      _ ≤ _ := hh
      _ ≤ (4*r)^(m+1)*dx.real (ball (0:E) 1)*
          (16/d*r*(U*(8*r)^m*(1-⟪w,avg μ ν x (8*r)⟫))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hu hn) (by positivity))
          (mul_nonneg (by positivity) measureReal_nonneg)
      _ = _ := by unfold B; simp only [mul_pow,pow_succ]; ring
  refine ⟨hw,fun y hy hf => order x y (mem_closedBall_self hp.le) hy hxF.2 hf,?_⟩
  intro y hy hf
  have hh := order y x hy (mem_closedBall_self hp.le) hf hxF.1
  rw [inner_sub_right] at hh ⊢
  linarith

end Maggi.Water
