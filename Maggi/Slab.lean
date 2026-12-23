import Maggi.Theorem

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An oriented slab encodes both caps. Its normal points out of F. -/
structure Slab (F : Set E) (x : E) (r e : ℝ) (v : E) : Prop where
  unit : ‖v‖ = 1
  inside : ∀ y ∈ closedBall x r, y ∈ closure F → ⟪v,y-x⟫ ≤ e*r
  outside : ∀ y ∈ closedBall x r, y ∈ closure Fᶜ → -(e*r) ≤ ⟪v,y-x⟫

variable {F : Set E} {x z v w : E} {r e d : ℝ}

omit [InnerProductSpace ℝ E] in
theorem sides (F : Set E) (y : E) : y ∈ closure F ∨ y ∈ closure Fᶜ := by
  by_cases h : y ∈ F
  · exact .inl (subset_closure h)
  · exact .inr (subset_closure h)

theorem Slab.edge (h : Slab F x r e v) (hz : z ∈ frontier F) (hd : dist z x ≤ r) :
    |⟪v,z-x⟫| ≤ e*r := by
  rw [frontier_eq_closure_inter_closure] at hz
  exact abs_le.mpr ⟨h.outside z hd hz.2, h.inside z hd hz.1⟩

theorem Slab.move (h : Slab F x (2*r) (e/4) v) (hz : z ∈ frontier F)
    (hd : dist z x ≤ r) : Slab F z r e v := by
  have h₀ := abs_le.mp (h.edge hz (by linarith [dist_nonneg (x:=z) (y:=x)]))
  have inc (y : E) (hy : y ∈ closedBall z r) : y ∈ closedBall x (2*r) :=
    mem_closedBall.mpr (by linarith [mem_closedBall.mp hy, dist_triangle y z x])
  constructor
  · exact h.unit
  · intro y hy hf
    rw [show y-z = (y-x)-(z-x) by abel, inner_sub_right]
    linarith [h.inside y (inc y hy) hf]
  · intro y hy hf
    rw [show y-z = (y-x)-(z-x) by abel, inner_sub_right]
    linarith [h.outside y (inc y hy) hf]

/- Two opposed probes in the common ball rule out a large change of direction.
Using both probes cancels even an unknown offset of the second plane. -/
set_option maxHeartbeats 500000 in
theorem Slab.compare (h : Slab F x r e v) (k : Slab F z r d w)
    (hr : 0 < r) (he : 0 ≤ e) (hd : 0 ≤ d) (hx : dist x z ≤ r/2) :
    dist v w ≤ 4 * (e+d) := by
  rw [dist_eq_norm]
  by_contra! hbig
  have hp : 0 < ‖v-w‖ := by linarith
  let t := r / (2*‖v-w‖)
  let u := t • (v-w)
  have ht : 0 < t := by unfold t; positivity
  have hn : ‖u‖ = r/2 := by
    rw [show u = t • (v-w) from rfl, norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    field_simp; ring
  have hv : ⟪v,u⟫ = r*‖v-w‖/4 := by
    have a := norm_sub_sq_real v w
    rw [h.unit,k.unit] at a
    unfold u t
    rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, h.unit]
    have eq : 1^2 - ⟪v,w⟫ = ‖v-w‖^2/2 := by linarith
    rw [eq]
    field_simp
    ring
  have hw : ⟪w,u⟫ = -(r*‖v-w‖/4) := by
    have a : ⟪v-w,u⟫ = r*‖v-w‖/2 := by
      unfold u t
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
      ring
    rw [inner_sub_left] at a
    linarith
  have hp₁ : dist (x+u) x = r/2 := by simpa [dist_eq_norm] using hn
  have hp₂ : dist (x-u) x = r/2 := by simpa [dist_eq_norm, sub_eq_add_neg] using hn
  have hp₃ : x+u ∈ closure Fᶜ := by
    refine (sides F _).resolve_left fun hh => ?_
    have hu := h.inside _ (mem_closedBall.mpr (hp₁.le.trans (half_le_self hr.le))) hh
    rw [add_sub_cancel_left,hv] at hu
    nlinarith
  have hp₄ : x-u ∈ closure F := by
    refine (sides F _).resolve_right fun hh => ?_
    have hu := h.outside _ (mem_closedBall.mpr (hp₂.le.trans (half_le_self hr.le))) hh
    rw [show x-u-x = -u by abel,inner_neg_right,hv] at hu
    nlinarith
  have a := k.outside _ (mem_closedBall.mpr (by linarith [dist_triangle (x+u) x z] :
    dist (x+u) z ≤ r)) hp₃
  have b := k.inside _ (mem_closedBall.mpr (by linarith [dist_triangle (x-u) x z] :
    dist (x-u) z ≤ r)) hp₄
  rw [show x+u-z = x-z+u by abel,inner_add_right,hw] at a
  rw [show x-u-z = x-z-u by abel,inner_sub_right,hw] at b
  nlinarith

end Maggi.Water
