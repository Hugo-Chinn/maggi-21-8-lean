import Maggi.TestField
open scoped RealInnerProductSpace
open Maggi.Water
namespace Referee

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At x=z=0 and r=1 the affine function is identically one on the boundary plane.
    Yet the sharp intermediate bound on p. 14 fails at y=v/8 off that plane. -/
theorem sharp_bound_counterexample (v : E) (hv : ‖v‖ = 1) :
    let b := (256 : ℝ) • v
    let t := (1:ℝ)/2
    let y := ((1:ℝ)/8) • v
    (∀ u : E, ⟪v,u⟫ = 0 → 1 + ⟪b,u⟫ = 1) ∧
    ‖y‖ < t/2 ∧ cutoff t y = 3/64 ∧
    ‖probe t 1 b y‖ = 441/32768 ∧
    ‖probe t 1 b y‖ - (t^5/16 + ‖b‖ * t^6/384) = 107/98304 ∧
    0 < ‖probe t 1 b y‖ - (t^5/16 + ‖b‖ * t^6/384) := by
  dsimp only
  constructor
  · intro u hu
    rw [real_inner_smul_left,hu,mul_zero,add_zero]
  have hy : ‖((1:ℝ)/8) • v‖ = 1/8 := by
    norm_num [norm_smul,hv]
  have hs : cutoff (1/2) (((1:ℝ)/8) • v) = 3/64 := by
    norm_num [cutoff,hy,max_def]
  have hX : ‖probe (1/2) 1 ((256:ℝ) • v) (((1:ℝ)/8) • v)‖ = 441/32768 := by
    rw [probe,hs,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
        hv,smul_smul,smul_smul,← add_smul,norm_smul,hv]
    norm_num
  rw [hy,hs,hX]
  norm_num [norm_smul,hv]
#print axioms sharp_bound_counterexample
end Referee
