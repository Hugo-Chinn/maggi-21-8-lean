import Maggi.Phases
import Mathlib.MeasureTheory.Group.Prod

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure] [Nontrivial E]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

omit [Nontrivial E] in
theorem pairs {S T : Set E} (hs : MeasurableSet S) (ht : MeasurableSet T)
    {R C : ℝ} (hc : 0 ≤ C)
    (h : ∀ v : E, (∃ y ∈ S, y+v ∈ T) → v ∈ ball 0 R ∧
      dx {y | y ∈ S ∧ y+v ∈ T} ≤ ENNReal.ofReal C) :
    dx.real S * dx.real T ≤ dx.real (ball 0 R) * C := by
  let U := (fun z : E × E => (z.2,z.2+z.1)) ⁻¹' (S ×ˢ T)
  have eq : dx S * dx T = (dx.prod dx) U := by
    rw [← Measure.prod_prod]
    exact ((measurePreserving_prod_add_swap dx dx).measure_preimage
      (hs.prod ht).nullMeasurableSet).symm
  have hu : MeasurableSet U := (hs.prod ht).preimage (measurable_snd.prodMk
    (measurable_snd.add measurable_fst))
  have hh : dx S * dx T ≤ dx (ball 0 R) * ENNReal.ofReal C := by
    rw [eq,Measure.prod_apply hu,mul_comm,← setLIntegral_const,← lintegral_indicator measurableSet_ball]
    apply lintegral_mono
    intro v
    by_cases he : ∃ y ∈ S, y+v ∈ T
    · rw [Set.indicator_of_mem (h v he).1]
      exact (h v he).2
    have hn : Prod.mk v ⁻¹' U = ∅ := eq_empty_of_subset_empty
      (fun y hy => False.elim (he ⟨y,hy.1,hy.2⟩))
    dsimp only
    rw [hn,measure_empty]
    exact bot_le
  have res := ENNReal.toReal_mono (ENNReal.mul_ne_top measure_ball_lt_top.ne
    ENNReal.ofReal_ne_top) hh
  rwa [ENNReal.toReal_mul,ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at res


/-- A directional translation inequality, with no minimality assumption. -/
def Translate (dx : Measure E) (A F : Set E) (μ : Measure E) (ν : E → E) : Prop :=
  ∀ x : E, ∀ r : ℝ, 0 < r → closedBall x (8*r) ⊆ A →
    ∀ w : E, ‖w‖ = 1 → ∀ v : E, ‖v‖ < 4*r → ∀ L : ℝ, 0 < L →
    ‖v‖^2 ≤ 2*L*⟪w,v⟫ →
      dx {y | y ∈ ball x (2*r) ∧ y ∈ Fᶜ ∧ y+v ∈ F} ≤
        ENNReal.ofReal (L*cost μ ν (closedBall x (8*r)) w)

set_option maxHeartbeats 600000 in
omit [Nontrivial E] [IsLocallyFiniteMeasure μ] in
theorem wrong_order (h : Represents dx A F μ ν) (tr : Translate dx A F μ ν)
    {x a b w : E} {d r s : ℝ} (hr : 0 < r) (ha : closedBall x (8*r) ⊆ A)
    (hw : ‖w‖ = 1) (hd : 0 < d) (hs : s ≤ r) (hs' : s ≤ d*r/4)
    (hax : a ∈ closedBall x r) (hbx : b ∈ closedBall x r)
    (bad : d*r < ⟪w,b-a⟫) :
    dx.real (Fᶜ ∩ ball a s) * dx.real (F ∩ ball b s) ≤
      dx.real (ball 0 (4*r)) * ((16/d*r)*cost μ ν (closedBall x (8*r)) w) := by
  have hn := h.toPolar.nonneg hw (closedBall x (8*r))
  apply pairs (h.measurableSet.compl.inter measurableSet_ball)
    (h.measurableSet.inter measurableSet_ball) (by positivity)
  rintro v ⟨y,hy,hv⟩
  have small {u p : E} (hu : u ∈ ball p s) (hp : p ∈ closedBall x r) : dist u x < 2*r := by
    linarith [mem_ball.mp hu,mem_closedBall.mp hp,dist_triangle u p x]
  have nv : ‖v‖ < 4*r := by
    have hh := dist_triangle_right (y+v) y x
    rw [dist_eq_norm (y+v) y,add_sub_cancel_left] at hh
    linarith [small hy.2 hax,small hv.2 hbx]
  refine ⟨by simpa using nv, (measure_mono (fun u hu =>
    show u ∈ {z | z ∈ ball x (2*r) ∧ z ∈ Fᶜ ∧ z+v ∈ F} from
      ⟨mem_ball.mpr (small hu.1.2 hax),hu.1.1,hu.2.1⟩)).trans
    (tr x r hr ha w hw v nv _ (by positivity) ?_)⟩
  have near {u p : E} (hu : u ∈ ball p s) : |⟪w,u-p⟫| < s := by
    refine (abs_real_inner_le_norm _ _).trans_lt ?_
    rw [hw,one_mul,← dist_eq_norm]
    exact hu
  have l := abs_lt.mp (near hy.2)
  have k := abs_lt.mp (near hv.2)
  simp only [inner_sub_right,inner_add_right] at l k bad
  have hl : d*r/2 ≤ ⟪w,v⟫ := by linarith
  calc
    _ ≤ (4*r)^2 := pow_le_pow_left₀ (norm_nonneg _) nv.le 2
    _ = 2*(16/d*r)*(d*r/2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end Maggi.Water
