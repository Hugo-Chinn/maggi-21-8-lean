import Maggi.Orient
import Maggi.Zoom

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable [MeasurableSpace E] {μ : Measure E} {F S : Set E}
  {x v : E} {r e α τ M a q Λ γ : ℝ}

/-- Sharp mass upper bound and the two weighted mean inequalities.
The kernels are integrated on the original ball with a common normalization α. -/
structure Means (μ : Measure E) (F : Set E) (x : E) (r e : ℝ) (v : E)
    (α τ : ℝ) : Prop where
  upper : ∀ y ∈ frontier F, dist y x ≤ r/4 → α * mass μ x r (pos x r y) ≤ 1+τ
  plus : ∀ y ∈ frontier F, dist y x ≤ r/4 → 1+height x r e v y ≤
    α*(mass μ x r (pos x r y)+moment μ x r e v (pos x r y))+τ
  minus : ∀ y ∈ frontier F, dist y x ≤ r/4 → 1-height x r e v y ≤
    α*(mass μ x r (pos x r y)-moment μ x r e v (pos x r y))+τ

theorem Means.cancel (h : Means μ F x r e v α τ) {y : E} (hy : y ∈ frontier F)
    (hd : dist y x ≤ r/4) :
    |height x r e v y - α*moment μ x r e v (pos x r y)| ≤ 2*τ := by
  rw [abs_le]
  constructor <;> linarith only [h.plus y hy hd,h.minus y hy hd,h.upper y hy hd]

/- Quantitative replacement for passing to a subsequential harmonic limit. -/
set_option maxHeartbeats 700000 in
theorem Means.linear (h : Means μ F x r e v α τ) (hx : x ∈ frontier F)
    (hr : 0 < r) (hα : 0 ≤ α) (hM : α*μ.real (closedBall x r) ≤ M)
    {y : E} (hy : y ∈ frontier F) (hd : dist y x ≤ r*a) (ha : a ≤ 1/4)
    (est : |moment μ x r e v (pos x r y) - moment μ x r e v 0 -
      ⟪pos x r y,slopeVec μ x r e v⟫| ≤ 10*‖pos x r y‖^2*μ.real (closedBall x r)) :
    |height x r e v y - ⟪pos x r y,α • slopeVec μ x r e v⟫| ≤ 4*τ+10*M*a^2 := by
  have hx' := h.cancel hx (by rw [dist_self]; positivity)
  simp only [height,pos,sub_self,smul_zero,inner_zero_right,zero_div,zero_sub,abs_neg] at hx'
  have hy' := h.cancel hy (hd.trans (by nlinarith))
  have ht := mul_le_mul_of_nonneg_left est hα
  rw [← abs_of_nonneg hα,← abs_mul,abs_of_nonneg hα] at ht
  have hu : α*(10*‖pos x r y‖^2*μ.real (closedBall x r)) ≤ 10*M*a^2 := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (pos_le hr hd) 2
    have h₂ := mul_nonneg hα (measureReal_nonneg (μ := μ) (s := closedBall x r))
    linarith only [mul_le_mul_of_nonneg_left h₁ h₂,mul_le_mul_of_nonneg_right hM (sq_nonneg a)]
  have hh := ht.trans hu
  rw [abs_le] at hh hx' hy'
  rw [real_inner_smul_right,abs_le]
  constructor <;> linarith only [hh,hx',hy']

omit [MeasurableSpace E] in
theorem scale_back {y b : E} (hr : 0 < r) (he : 0 < e)
    (est : |height x r e v y - ⟪pos x r y,b⟫| ≤ q*a/2) :
    |⟪v-e • b,y-x⟫| ≤ (e*q)*(r*a)/2 := by
  have eq : ⟪v-e • b,y-x⟫ = (e*r) * (height x r e v y - ⟪pos x r y,b⟫) := by
    rw [height,pos,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_left,real_inner_comm b]
    field_simp
    ring
  rw [eq,abs_mul,abs_of_pos (mul_pos he hr)]
  exact (mul_le_mul_of_nonneg_left est (mul_pos he hr).le).trans (le_of_eq (by ring))

variable [BorelSpace E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ]

set_option maxHeartbeats 700000 in
theorem improve (h : Slab F x r e v) (hx : x ∈ frontier F) (hr : 0 < r) (he : 0 < e)
    (ha : 0 < a) (ha' : a ≤ 1/4) (hq : 0 < q) (hq' : q < 1)
    (hea : e < a) (hem : e*M ≤ 1/2) (hscale : 40*M*a ≤ q)
    (hs : ∀ᵐ y ∂μ.restrict (closedBall x r), y ∈ frontier F)
    (hα : 0 ≤ α) (hM : α*μ.real (closedBall x r) ≤ M)
    (mean : Means μ F x r e v α (q*a/16)) :
    ∃ u, Slab F x (r*a) (e*q) u := by
  obtain ⟨hb,ht⟩ := moments h hr he hs
  let b := α • slopeVec μ x r e v
  have hbn : ‖b‖ ≤ M := by
    unfold b
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left hb hα).trans hM
  have hw : 1/2 ≤ ⟪v-e • b,v⟫ := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,h.unit,real_inner_smul_left]
    have hc := real_inner_le_norm b v
    rw [h.unit,mul_one] at hc
    linarith [mul_le_mul_of_nonneg_left (hc.trans hbn) he.le]
  apply h.orient hr ha (by linarith) hea (mul_pos he hq).le
    ((mul_le_of_le_one_right he.le hq'.le).trans_lt (by linarith)) hw
  intro y hy hd
  apply scale_back hr he
  have hp := pos_le hr (show dist y x ≤ r*a from hd)
  exact (mean.linear hx hr hα hM hy hd ha' (ht _ (by linarith))).trans
    (by linarith [mul_le_mul_of_nonneg_right hscale ha.le])

end Maggi.Water
