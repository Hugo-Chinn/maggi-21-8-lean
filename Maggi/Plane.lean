import Maggi.Strip
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure] [Nontrivial E]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

open scoped symmDiff

/-- Euclidean reference calculation. Only half-spaces occur here. -/
structure Planes (dx : Measure E) (A : Set E) (m : ℕ) where
  c : ℝ
  hc : 0 < c
  flat : ∀ z v : E, ‖v‖ = 1 →
    ∃ σ : Measure E, IsLocallyFiniteMeasure σ ∧
      Represents dx A (below z v) σ (fun _ => v) ∧
      ∀ r : ℝ, 0 < r → c * mass σ z r 0 = r^m

def profile (z : E) (r : ℝ) (y : E) := weight 0 (pos z r y)

variable {x z : E} {r : ℝ}
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem profile_formula (hr : 0 < r) (y : E) :
    profile z r y = max (1/4-(dist y z/r)^2) 0 ^ 2 := by
  simp only [profile,weight,sub_zero,pos,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),← dist_eq_norm,div_eq_inv_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem profile_bounds (hr : 0 < r) (hd : dist z x ≤ r/4) :
    Continuous (profile z r) ∧ (∀ y, profile z r y ∈ Icc (0:ℝ) 1) ∧
    tsupport (profile z r) ⊆ ball x r ∧
    (∀ y ∈ closedBall x r, ∀ u ∈ closedBall x r,
      |profile z r y - profile z r u| ≤ (4/r)*dist y u) := by
  let a := fun y => dist y z / r
  let f := fun y => max (1/4-a y ^ 2) 0
  have eq (y : E) : profile z r y = f y ^ 2 := profile_formula hr y
  have b (y : E) : 0 ≤ f y ∧ f y ≤ 1/4 :=
    ⟨le_max_right _ _,max_le (by linarith [sq_nonneg (a y)]) (by norm_num)⟩
  have lim (y : E) (hy : y ∈ closedBall x r) : 0 ≤ a y ∧ a y ≤ 2 :=
    ⟨div_nonneg dist_nonneg hr.le,(div_le_iff₀ hr).mpr
      (by linarith [mem_closedBall.mp hy,dist_triangle_right y z x])⟩
  refine ⟨by unfold profile weight pos; fun_prop,?_,?_,?_⟩
  · intro y
    rw [eq]
    exact ⟨sq_nonneg _,by nlinarith [(b y).1,(b y).2]⟩
  · refine (closure_minimal ?_ (show IsClosed (closedBall z (r/2)) from isClosed_closedBall)).trans ?_
    · intro y hy
      by_contra hn
      have hh : 1/2 ≤ a y := (le_div_iff₀ hr).mpr
        (by linarith [not_le.mp (mt mem_closedBall.mpr hn)])
      exact hy (by rw [eq]; unfold f; rw [max_eq_right (by nlinarith : 1/4-a y^2 ≤ 0)]; ring)
    intro y hy
    exact mem_ball.mpr (by linarith [mem_closedBall.mp hy,dist_triangle y z x])
  intro y hy u hu
  have ha : |a y - a u| ≤ dist y u / r := by
    unfold a
    rw [← sub_div,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hr.le
  have hf : |f y - f u| ≤ 4/r*dist y u := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left,abs_sub_comm, sq_sub_sq,abs_mul,
      abs_of_nonneg (add_nonneg (lim y hy).1 (lim u hu).1),mul_comm]
    have hv : a y + a u ≤ 4 := by linarith [(lim y hy).2,(lim u hu).2]
    calc
      _ ≤ 4*(dist y u/r) := by
        rw [mul_comm]; exact mul_le_mul hv ha (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  rw [eq,eq,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (b y).1 (b u).1)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(b y).2,(b u).2])).trans hf

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
theorem recenter (μ : Measure E) (hr : 0 < r) (hd : dist z x ≤ r/4) :
    mass μ x r (pos x r z) = (∫ y in closedBall x r, profile z r y ∂μ) ∧
    (∫ y in closedBall x r, profile z r y ∂μ) = mass μ z r 0 := by
  constructor
  · unfold mass
    apply integral_congr_ae
    filter_upwards with y
    rw [profile,weight,weight,sub_zero,pos,pos,pos,← smul_sub,show y-x-(z-x) = y-z by abel]
  have hs := (profile_bounds hr hd).2.2.1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x r)
    (fun y hy => by by_contra hn; exact hy (ball_subset_closedBall (hs (subset_tsupport _ hn)))),
    mass,setIntegral_eq_integral_of_forall_compl_eq_zero (weight_zero hr)]
  rfl

end Maggi.Water
