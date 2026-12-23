import Maggi.Reduction

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonempty geometric regression example. The half-space is an actual
subset of the ambient Euclidean space. No coordinates are provided as input. -/
def half (v : E) := {y : E | ⟪v,y⟫ ≤ 0}

theorem half_slab {v : E} (hv : ‖v‖ = 1) {r e : ℝ} (hr : 0 ≤ r) (he : 0 ≤ e) :
    Slab (half v) 0 r e v := by
  have hc : Continuous (fun y : E => ⟪v,y⟫) := continuous_const.inner continuous_id
  have hclosed : IsClosed (half v) := isClosed_le hc continuous_const
  have incl : closure (half v)ᶜ ⊆ {y : E | 0 ≤ ⟪v,y⟫} :=
    closure_minimal (fun y h => (not_le.mp (show ¬ ⟪v,y⟫ ≤ 0 from h)).le) (isClosed_le continuous_const hc)
  refine ⟨hv,?_,?_⟩
  · intro y _ hy
    rw [hclosed.closure_eq] at hy
    rw [sub_zero]
    exact le_trans hy (mul_nonneg he hr)
  intro y _ hy
  rw [sub_zero]
  exact le_trans (neg_nonpos.mpr (mul_nonneg he hr)) (incl hy)

theorem half_zero {v : E} (hv : ‖v‖ = 1) : (0:E) ∈ frontier (half v) := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (by simp [half]),Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  refine ⟨(ε/2) • v,?_,?_⟩
  · simp [half,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,hε]
  rw [dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hε),hv,mul_one]
  exact half_lt_self hε

theorem half_chart [FiniteDimensional ℝ E] {m : ℕ} (dim : Module.finrank ℝ E = m+1)
    {v : E} (hv : ‖v‖ = 1) {γ : ℝ} (hg : 0 < γ) :
    AdaptedGraph (S := univ ∩ frontier (half v)) ⟨0,mem_univ _,half_zero hv⟩
      v γ (EuclideanSpace ℝ (Fin m)) := by
  have zero (y : E) (hy : y ∈ frontier (half v)) : ⟪v,y⟫ = 0 :=
    frontier_le_subset_eq (continuous_const.inner continuous_id) continuous_const hy
  let g : Field (half v) 0 v 1 γ := {
    N := fun _ => v
    C := 0
    hC := le_rfl
    init := half_slab hv (by norm_num) (by norm_num)
    unit := fun _ _ => hv
    near := fun _ _ => by norm_num
    pair := by
      intro y hy z hz _
      simp [inner_sub_right,zero y hy.2,zero z hz.2]
      positivity
  }
  obtain ⟨f,onto⟩ := coordinates dim hv
  exact g.graph f one_pos hg (subset_univ _) ⟨mem_univ _,half_zero hv⟩ onto

end Maggi.Water
