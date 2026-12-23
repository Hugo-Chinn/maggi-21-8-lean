import Maggi.Slab

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial C¹ weight, supported in the half ball. Its normalizing factor
is kept outside the integral. -/
def weight (p u : E) := max (1/4-‖u-p‖^2) 0 ^ 2

def grad (u : E) := (4 * max (1/4-‖u‖^2) 0) • u

private theorem taylorPos (a b : ℝ) :
    |max b 0 ^ 2 - max a 0 ^ 2 - 2*max a 0*(b-a)| ≤ (b-a)^2 := by
  rcases le_total a 0 with h | h <;> rcases le_total b 0 with k | k
  all_goals simp only [max_eq_left,max_eq_right,h,k,abs_le]
  all_goals constructor <;> nlinarith [sq_nonneg (b-a)]

theorem grad_bound {u : E} (hu : ‖u‖ ≤ 1) : ‖grad u‖ ≤ 1 := by
  have h : max (1/4-‖u‖^2) 0 ≤ 1/4 := max_le (by nlinarith) (by norm_num)
  rw [grad,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hu).trans (by linarith)

theorem kernel_estimate {p u : E} (hp : ‖p‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    |weight p u - weight 0 u - ⟪p,grad u⟫| ≤ 10*‖p‖^2 := by
  let a := 1/4-‖u‖^2
  let b := 1/4-‖u-p‖^2
  have eq : b-a = 2*⟪p,u⟫-‖p‖^2 := by
    unfold b a
    rw [norm_sub_sq_real,real_inner_comm]
    ring
  have ht : |b-a| ≤ 3*‖p‖ := by
    have he := (abs_real_inner_le_norm p u).trans (mul_le_of_le_one_right (norm_nonneg p) hu)
    rw [eq,abs_le]
    rw [abs_le] at he
    constructor <;> nlinarith [norm_nonneg p]
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  have hh := (taylorPos a b).trans hs
  have hmax : max a 0 ≤ 1/4 := max_le (by unfold a; nlinarith) (by norm_num)
  have low : 0 ≤ max a 0 := le_max_right _ _
  rw [weight,weight,sub_zero,grad,real_inner_smul_right]
  change |max b 0 ^ 2 - max a 0 ^ 2 - 4 * max a 0 * ⟪p,u⟫| ≤ _
  rw [eq,abs_le] at hh
  rw [abs_le]
  constructor <;> nlinarith only [hh,mul_le_mul_of_nonneg_right hmax (sq_nonneg ‖p‖),
    mul_nonneg low (sq_nonneg ‖p‖),sq_nonneg ‖p‖]

def pos (x : E) (r : ℝ) (y : E) := r⁻¹ • (y-x)
def height (x : E) (r e : ℝ) (v y : E) := ⟪v,pos x r y⟫/e

theorem pos_le {x y : E} {r a : ℝ} (hr : 0 < r) (hy : dist y x ≤ r*a) :
    ‖pos x r y‖ ≤ a := by
  rw [pos,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),← dist_eq_norm,← div_eq_inv_mul]
  exact (div_le_iff₀' hr).mpr hy

theorem Slab.height_le {x v y : E} {r e : ℝ} {F : Set E}
    (h : Slab F x r e v) (hr : 0 < r) (he : 0 < e)
    (hf : y ∈ frontier F) (hy : dist y x ≤ r) : |height x r e v y| ≤ 1 := by
  rw [height,pos,real_inner_smul_right,abs_div,abs_of_pos he,abs_mul,
    abs_of_pos (inv_pos.mpr hr),← div_eq_inv_mul]
  exact (div_le_one he).mpr ((div_le_iff₀ hr).mpr (h.edge hf hy))

variable [MeasurableSpace E] (μ : Measure E) (x : E) (r e : ℝ) (v : E)
def mass (p : E) := ∫ y in closedBall x r, weight p (pos x r y) ∂μ
def moment (p : E) :=
  ∫ y in closedBall x r, height x r e v y * weight p (pos x r y) ∂μ
def slopeVec := ∫ y in closedBall x r, height x r e v y • grad (pos x r y) ∂μ

variable [BorelSpace E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ]
  {μ x r e v} {F : Set E}
set_option maxHeartbeats 1000000 in
theorem moments (h : Slab F x r e v) (hr : 0 < r) (he : 0 < e)
    (hs : ∀ᵐ y ∂μ.restrict (closedBall x r), y ∈ frontier F) :
    ‖slopeVec μ x r e v‖ ≤ μ.real (closedBall x r) ∧
    ∀ p : E, ‖p‖ ≤ 1 →
      |moment μ x r e v p - moment μ x r e v 0 - ⟪p,slopeVec μ x r e v⟫| ≤
      10*‖p‖^2*μ.real (closedBall x r) := by
  have point : ∀ᵐ y ∂μ.restrict (closedBall x r),
      |height x r e v y| ≤ 1 ∧ ‖pos x r y‖ ≤ 1 := by
    filter_upwards [hs,ae_restrict_mem measurableSet_closedBall] with y hf hy
    exact ⟨h.height_le hr he hf (mem_closedBall.mp hy),pos_le hr (by simpa using mem_closedBall.mp hy)⟩
  have hi : IntegrableOn (fun y => height x r e v y • grad (pos x r y)) (closedBall x r) μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (by unfold height grad pos; fun_prop)
  have hj (p : E) : IntegrableOn (fun y => height x r e v y * weight p (pos x r y))
      (closedBall x r) μ := ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
        (by unfold height weight pos; fun_prop)
  constructor
  · rw [← one_mul (μ.real _)]
    apply norm_setIntegral_le_of_norm_le_const_ae measure_closedBall_lt_top
    filter_upwards [point] with y hy
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_one₀ hy.1 (norm_nonneg _) (grad_bound hy.2)
  intro p hp
  have hdiff : IntegrableOn (fun y => height x r e v y * weight p (pos x r y) -
      height x r e v y * weight 0 (pos x r y)) (closedBall x r) μ :=
    Integrable.sub (hj p) (hj 0)
  rw [moment,moment,slopeVec,← integral_inner hi,← integral_sub (hj p) (hj 0),
    ← integral_sub hdiff (Integrable.const_inner p hi),← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const_ae measure_closedBall_lt_top
  filter_upwards [point] with y hy
  rw [real_inner_smul_right,← mul_sub,← mul_sub,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hy.1).trans (kernel_estimate hp hy.2)

end Maggi.Water
