import Maggi.Local

open Metric Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal

noncomputable section
namespace Maggi
variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Orthogonal coordinates whose last axis is v. -/
structure Frame (v : E) (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B] where
  P : E →L[ℝ] B
  unit : ‖v‖ = 1
  split : ∀ a b, ⟪a,b⟫ = ⟪P a,P b⟫ + ⟪v,a⟫ * ⟪v,b⟫

namespace Frame
variable {v : E} (f : Frame v B)

theorem pythagoras (a : E) : ‖a‖^2 = ‖f.P a‖^2 + ⟪v,a⟫^2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using f.split a a

theorem proj (a : E) : ‖f.P a‖ ≤ ‖a‖ :=
  le_of_sq_le_sq (by nlinarith [f.pythagoras a, sq_nonneg ⟪v,a⟫]) (norm_nonneg _)

include f in
theorem axis (a : E) : |⟪v,a⟫| ≤ ‖a‖ := by
  simpa [f.unit] using abs_real_inner_le_norm v a

include f in
theorem vertical {u : E} (h : dist u v ≤ 1/2) : 1/2 ≤ ⟪v,u⟫ := by
  have hh := f.axis (u-v)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, f.unit] at hh
  rw [dist_eq_norm] at h
  linarith [(abs_le.mp hh).1]

def slope (w : E) : B →L[ℝ] ℝ := (-⟪v,w⟫⁻¹) • innerSL ℝ (f.P w)

theorem slope_eq {w : E} (hw : 1/2 ≤ ⟪v,w⟫) (t : B) :
    ⟪v,w⟫ * f.slope w t = -⟪f.P w,t⟫ := by
  change ⟪v,w⟫ * (-⟪v,w⟫⁻¹ * ⟪f.P w,t⟫) = _
  have hp : 0 < ⟪v,w⟫ := by linarith
  field_simp; ring

theorem slope_bound {w : E} (hw : 1/2 ≤ ⟪v,w⟫) (hw' : ‖w‖ = 1) (t : B) :
    |f.slope w t| ≤ 2*‖t‖ := by
  have h := congrArg abs (f.slope_eq hw t)
  rw [abs_mul, abs_of_pos (show 0 < ⟪v,w⟫ by linarith), abs_neg] at h
  have hp := (abs_real_inner_le_norm (f.P w) t).trans
    (mul_le_mul_of_nonneg_right (f.proj w) (norm_nonneg t))
  rw [hw'] at hp
  nlinarith [abs_nonneg (f.slope w t)]

theorem slope_lip {u w : E} (hu : 1/2 ≤ ⟪v,u⟫) (hw : 1/2 ≤ ⟪v,w⟫)
    (hw' : ‖w‖ = 1) :
    dist (f.slope u) (f.slope w) ≤ 6 * dist u w := by
  rw [dist_eq_norm, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro t
  rw [ContinuousLinearMap.sub_apply, Real.norm_eq_abs]
  have he : ⟪v,u⟫ * (f.slope u t - f.slope w t) =
      -⟪f.P (u-w),t⟫ - ⟪v,u-w⟫ * f.slope w t := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    linarith only [f.slope_eq hu t, f.slope_eq hw t]
  have h₁ := (abs_real_inner_le_norm (f.P (u-w)) t).trans
    (mul_le_mul_of_nonneg_right (f.proj _) (norm_nonneg _))
  have h₂ := mul_le_mul (f.axis (u-w)) (f.slope_bound hw hw' t)
    (abs_nonneg _) (norm_nonneg _)
  have h := (congrArg abs he).le.trans (abs_sub _ _)
  rw [abs_mul, abs_of_pos (show 0 < ⟪v,u⟫ by linarith), abs_neg, abs_mul] at h
  nlinarith only [h,h₁,h₂,mul_le_mul_of_nonneg_right hu (abs_nonneg (f.slope u t - f.slope w t))]

/-- If one normal close to the axis is orthogonal to a chord, then
horizontal projection separates its endpoints quantitatively. -/
theorem separation {z y w : E} (hw : dist w v ≤ 1/2) (orth : ⟪w,y-z⟫ = 0) :
    dist z y ≤ 2 * dist (f.P z) (f.P y) := by
  have hh := abs_real_inner_le_norm (w-v) (y-z)
  rw [inner_sub_left, orth, zero_sub, abs_neg] at hh
  rw [dist_eq_norm] at hw
  have h := hh.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm, ← map_sub]
  exact le_of_sq_le_sq (by nlinarith [f.pythagoras (y-z),sq_nonneg ‖y-z‖]) (by positivity)

theorem remainder {z y u w : E} {ω : ℝ} (hu : 1/2 ≤ ⟪v,u⟫)
    (orth : ⟪w,y-z⟫ = 0) (hd : dist u w ≤ ω) (hω : 0 ≤ ω)
    (sep : dist z y ≤ 2 * dist (f.P z) (f.P y)) :
    ‖⟪v,y⟫ - ⟪v,z⟫ - f.slope u (f.P y - f.P z)‖ ≤ 6 * ω * ‖f.P y - f.P z‖ := by
  have he : ⟪v,u⟫ * (⟪v,y-z⟫ - f.slope u (f.P (y-z))) = ⟪u-w,y-z⟫ := by
    rw [mul_sub, f.slope_eq hu, inner_sub_left, orth, f.split u]
    ring
  rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm, ← map_sub] at sep
  rw [dist_eq_norm] at hd
  have hh := ((congrArg abs he).le.trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul hd sep (norm_nonneg _) hω)
  rw [abs_mul, abs_of_pos (show 0 < ⟪v,u⟫ by linarith)] at hh
  rw [Real.norm_eq_abs, ← inner_sub_right, ← map_sub]
  have hl := mul_le_mul_of_nonneg_right hu (abs_nonneg (⟪v,y-z⟫ - f.slope u (f.P (y-z))))
  nlinarith only [hh,hl,mul_nonneg hω (norm_nonneg (f.P (y-z)))]

end Frame
end Maggi
