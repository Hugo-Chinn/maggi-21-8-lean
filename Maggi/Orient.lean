import Maggi.Projection
import Maggi.Kernel

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {F : Set E} {x y w v : E} {d r a e : ℝ}

theorem noCap (hy : y ∈ closure F) (hd : y ∈ closedBall x r)
    (edge : ∀ z ∈ frontier F, z ∈ closedBall x r → ⟪w,z-x⟫ ≤ d)
    (b : E) (hb : b ∈ closure Fᶜ) (hb' : b ∈ closedBall x r)
    (high : d < ⟪w,b-x⟫) : ⟪w,y-x⟫ ≤ d := by
  by_contra! h
  let T := closedBall x r ∩ {z | d + ⟪w,x⟫ < ⟪w,z⟫}
  have hc : Convex ℝ T := (convex_closedBall x r).inter
    (convex_halfSpace_gt (innerSL ℝ w).isLinear (d + ⟪w,x⟫))
  rw [inner_sub_right] at high h
  obtain ⟨z,⟨hz,hz'⟩,hf⟩ := crossing hc.isPreconnected
    (show y ∈ T from ⟨hd,by change d + ⟪w,x⟫ < ⟪w,y⟫; linarith⟩)
    (show b ∈ T from ⟨hb',by change d + ⟪w,x⟫ < ⟪w,b⟫; linarith⟩) hy hb
  have he := edge z hf hz
  rw [inner_sub_right] at he
  exact (not_lt.mpr (by linarith : ⟪w,z⟫ ≤ d + ⟪w,x⟫)) hz'

set_option maxHeartbeats 500000 in
theorem Slab.orient (h : Slab F x r e v) (hr : 0 < r)
    (ha : 0 < a) (ha1 : a ≤ 1) (he : e < a)
    (hd : 0 ≤ d) (hd' : d < 1) (hw : 1/2 ≤ ⟪w,v⟫)
    (edge : ∀ z ∈ frontier F, z ∈ closedBall x (r*a) →
      |⟪w,z-x⟫| ≤ d*(r*a)/2) :
    ∃ u, Slab F x (r*a) d u := by
  have hn : 1/2 ≤ ‖w‖ := hw.trans ((real_inner_le_norm _ _).trans (by rw [h.unit,mul_one]))
  have hp : 0 < ‖w‖ := by linarith
  let t := r*a
  have ht := mul_pos hr ha
  have le := mul_le_of_le_one_right hr.le ha1
  have up : x+t • v ∈ closedBall x t := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,h.unit,
      Real.norm_eq_abs,abs_of_pos ht,mul_one]
  have dn : x-t • v ∈ closedBall x t := by
    rw [mem_closedBall,dist_eq_norm,show x-t • v-x = -(t • v) by abel,norm_neg,norm_smul,
      h.unit,Real.norm_eq_abs,abs_of_pos ht,mul_one]
  have top : x+t • v ∈ closure Fᶜ := by
    refine (sides _ _).resolve_left fun hh => ?_
    have hu := h.inside _ (closedBall_subset_closedBall le up) hh
    rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq,h.unit] at hu
    unfold t at hu
    nlinarith
  have bot : x-t • v ∈ closure F := by
    refine (sides _ _).resolve_right fun hh => ?_
    have hu := h.outside _ (closedBall_subset_closedBall le dn) hh
    rw [show x-t • v-x = -(t • v) by abel,inner_neg_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,h.unit] at hu
    unfold t at hu
    nlinarith
  have big : d*t/2 < t*⟪w,v⟫ := by change 0 < t at ht; nlinarith
  have small : d*t/2 ≤ ‖w‖*(d*t) := by
    linarith [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ d*t)]
  refine ⟨‖w‖⁻¹ • w,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · intro y hy hf
    rw [real_inner_smul_left,inv_mul_le_iff₀ hp]
    refine le_trans (noCap hf hy (fun z hz hz' => (abs_le.mp (edge z hz hz')).2)
      _ top up ?_) small
    rwa [add_sub_cancel_left,real_inner_smul_right]
  intro y hy hf
  have he' (z : E) (hz : z ∈ frontier Fᶜ) (hb : z ∈ closedBall x t) :
      ⟪-w,z-x⟫ ≤ d*t/2 := by
    rw [frontier_compl] at hz
    rw [inner_neg_left]
    exact neg_le.mp (abs_le.mp (edge z hz hb)).1
  have hh := noCap hf hy he' (x-t • v) (by rwa [compl_compl]) dn (by
    rw [show x-t • v-x = -(t • v) by abel,inner_neg_left,inner_neg_right,
      neg_neg,real_inner_smul_right]; exact big)
  rw [inner_neg_left] at hh
  rw [real_inner_smul_left,le_inv_mul_iff₀ hp,mul_neg]
  exact neg_le.mp (hh.trans small)

end Maggi.Water
