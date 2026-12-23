import Maggi.Polar

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section
namespace Maggi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Open cylinder. We use radius and half-height 3s, so that even the
closed ball of radius 2s is strictly inside. -/
def cyl (x : E) (s : ℝ) (w : E) : Set E :=
  {y | |⟪w, y-x⟫| < 3*s ∧ ‖y-x - ⟪w, y-x⟫ • w‖ < 3*s}

theorem cyl_mono {x w : E} {r s : ℝ} (h : r ≤ s) : cyl x r w ⊆ cyl x s w :=
  fun _ hy => ⟨hy.1.trans_le (by linarith), hy.2.trans_le (by linarith)⟩

theorem cyl_outer {x w : E} {s : ℝ} (hw : ‖w‖ = 1) :
    cyl x s w ⊆ closedBall x (6*s) := by
  intro y h
  obtain ⟨h₁,h₂⟩ := h
  rw [mem_closedBall, dist_eq_norm]
  have h := norm_sub_le (y-x - ⟪w, y-x⟫ • w) (-⟪w, y-x⟫ • w)
  rw [neg_smul, sub_neg_eq_add, sub_add_cancel, norm_neg, norm_smul, hw,
    Real.norm_eq_abs, mul_one] at h
  linarith

theorem common_ball {x z w : E} {t s : ℝ} (hw : ‖w‖ = 1)
    (hs : 0 < s) (ht : t ≤ s) (hd : dist x z ≤ t) :
    closedBall z t ⊆ cyl x s w := by
  intro y hy
  have hh : ‖y-x‖ < 3*s := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y x z, mem_closedBall.mp hy]
  refine ⟨(abs_real_inner_le_norm _ _).trans_lt (by rwa [hw, one_mul]), ?_⟩
  apply lt_of_le_of_lt _ hh
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, hw,
    mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ⟪w, y-x⟫]

variable [MeasurableSpace E]

/-- The normalization is s^m instead of (3s)^m. This multiplies the usual
cylindrical excess by the fixed constant 3^m. -/
def excess (μ : Measure E) (ν : E → E) (m : ℕ) (x : E) (s : ℝ) (w : E) :=
  cost μ ν (cyl x s w) w / s^m

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
  {ν : E → E} {m : ℕ} {a s t L : ℝ} {x z w : E}

theorem cyl_finite (μ : Measure E) [IsLocallyFiniteMeasure μ] (x : E) (s : ℝ)
    (hw : ‖w‖ = 1) : μ (cyl x s w) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (cyl_outer hw)) measure_closedBall_lt_top).ne

namespace Polar
variable (p : Polar μ ν)
include p

theorem shrink (hw : ‖w‖ = 1) (hs : 0 < s) (ha : 0 < a) (ha1 : a < 1) :
    a^m * excess μ ν m x (s*a) w ≤ excess μ ν m x s w := by
  unfold excess
  rw [mul_pow, ← mul_div_assoc, mul_comm (s^m), mul_div_mul_left _ _ (pow_pos ha m).ne']
  exact div_le_div_of_nonneg_right (p.mono hw (cyl_finite μ x s hw)
    (cyl_mono (mul_le_of_le_one_right hs.le ha1.le))) (by positivity)

/-- Comparison of a ball average and a cylinder direction at comparable scales. -/
theorem compare (hw : ‖w‖ = 1) (ha : 0 < a) (hL : 0 ≤ L)
    (hs : 0 < s) (hlo : s*a ≤ t) (ht : t ≤ s) (hd : dist x z ≤ t)
    (lower : t^m ≤ L * μ.real (closedBall z t))
    {Q : ℝ} (hQ : excess μ ν m x s w ≤ Q) :
    dist (avg μ ν z t) w ^ 2 ≤ (2*L/a^m) * Q := by
  have hcost := (p.mono hw (cyl_finite μ x s hw) (common_ball hw hs ht hd)).trans
    ((div_le_iff₀ (pow_pos hs m)).mp hQ)
  have hmass := (pow_le_pow_left₀ (mul_pos hs ha).le hlo m).trans lower
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos hs ha) m)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
    _ = L * (μ.real (closedBall z t) * dist (avg μ ν z t) w ^ 2) := by ring
    _ ≤ L * (2 * (Q * s^m)) := mul_le_mul_of_nonneg_left
      ((p.deviation hw z t).trans (mul_le_mul_of_nonneg_left hcost (by norm_num))) hL
    _ = _ := by rw [mul_pow]; field_simp; ring

theorem initial {u : E} (hu : ‖u‖ = 1)
    (limit : Tendsto (avg μ ν x) (𝓝[>] (0:ℝ)) (𝓝 u))
    {U : ℝ} (upper : ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (closedBall x r) ≤ U*r^m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ ball x r, excess μ ν m y r u ≤ δ := by
  have h7 : Tendsto (fun r : ℝ => 7*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id.const_mul (7:ℝ)) : Tendsto _ _ (𝓝 (7*(0:ℝ)))), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos (by norm_num) (mem_Ioi.mp hr)
  have hlim : Tendsto (fun r : ℝ => (U*7^m)*(1-⟪u, avg μ ν x (7*r)⟫))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, real_inner_self_eq_norm_sq, hu] using
      (((tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) (limit.comp h7))).const_mul (U*7^m))
  filter_upwards [h7.eventually upper, hlim.eventually (gt_mem_nhds hδ),
    self_mem_nhdsWithin] with r hr hd hr0
  intro y hy
  have inc : cyl y r u ⊆ closedBall x (7*r) := by
    intro z hz
    have h := mem_closedBall.mp (cyl_outer hu hz)
    rw [mem_closedBall]
    linarith [mem_ball.mp hy, dist_triangle z y x]
  have hnn : 0 ≤ 1 - ⟪u, avg μ ν x (7*r)⟫ := sub_nonneg.mpr
    ((real_inner_le_norm _ _).trans (by rw [hu, one_mul]; exact p.avg_norm _ _))
  have hpos := pow_pos (mem_Ioi.mp hr0) m
  refine (div_le_iff₀ hpos).mpr ((p.mono hu measure_closedBall_lt_top.ne inc).trans ?_)
  rw [p.ball_cost]
  exact (mul_le_mul_of_nonneg_right hr hnn).trans
    (by rw [mul_pow]; convert mul_le_mul_of_nonneg_right (mem_Iio.mp hd).le hpos.le using 1; ring)

end Polar
end Maggi
