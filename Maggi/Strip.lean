import Maggi.Glue

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure] [Nontrivial E]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

open scoped symmDiff
def below (z v : E) := {y : E | ⟪v,y-z⟫ ≤ 0}

set_option maxHeartbeats 900000 in
omit [Nontrivial E] in
theorem pack_strip {v z x : E} {r e : ℝ} {N : ℕ}
    (hr : 0 < r) (he : 0 < e) (hn : (N:ℝ)*(5*e) ≤ 1)
    (hv : ‖v‖ = 1) {S : Set E} (hm : MeasurableSet S) (inc : S ⊆ ball x r)
    (thin : ∀ y ∈ S, |⟪v,y-z⟫| ≤ 2*e*r) :
    (N:ℝ)*dx.real S ≤ dx.real (ball x (2*r)) := by
  let d := 5*e*r
  have hd : 0 < d := by unfold d; positivity
  let T := fun i : ℕ => (fun y : E => y + ((i:ℝ)*d) • v) ⁻¹' S
  have tm (i : ℕ) : MeasurableSet (T i) := hm.preimage (measurable_id.add_const _)
  have eq (i : ℕ) : dx (T i) = dx S := measure_preimage_add_right dx _ S
  have cap (i : ℕ) (y : E) (hy : y ∈ T i) : |⟪v,y-z⟫ + (i:ℝ)*d| ≤ 2*e*r := by
    have l := thin (y + ((i:ℝ)*d) • v) hy
    rw [add_sub_right_comm,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv] at l
    simpa using l
  have sep {i j : ℕ} (hij : i < j) {y : E} (hi : y ∈ T i) (hj : y ∈ T j) : False := by
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hgap := mul_le_mul_of_nonneg_right h hd.le
    have u := (abs_le.mp (cap i y hi)).1
    have l := (abs_le.mp (cap j y hj)).2
    unfold d at *
    nlinarith only [u,l,hgap,mul_pos he hr]
  have pair : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj => (lt_or_gt_of_ne ne).elim
      (fun h => sep h hi hj) (fun h => sep h hj hi)
  have sub : (⋃ i ∈ Finset.range N, T i) ⊆ ball x (2*r) := by
    intro y hy
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hy
    have le : (i:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hi).le
    have len : dist y (y+((i:ℝ)*d) • v) ≤ r := by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,
        Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right le hd.le).trans (by
        unfold d
        linarith [mul_le_mul_of_nonneg_right hn hr.le])
    have hx := mem_ball.mp (inc (show y+((i:ℝ)*d) • v ∈ S from hi'))
    exact mem_ball.mpr (by linarith [dist_triangle y (y+((i:ℝ)*d) • v) x])
  have fin : dx S ≠ ⊤ := ((measure_mono inc).trans_lt measure_ball_lt_top).ne
  have hh := measureReal_mono (μ := dx) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset pair (fun i _ => tm i) (fun i _ => by rwa [eq])] at hh
  simpa [measureReal_def,eq] using hh

omit [Nontrivial E] in
theorem strip_volume (dx : Measure E) [dx.IsAddHaarMeasure] {v z x : E} {r e : ℝ} {N : ℕ}
    (hr : 0 < r) (he : 0 < e) (hn : (N:ℝ)*(5*e) ≤ 1)
    (h : MeasurableSet F) (sl : Slab F x r e v)
    (hz : z ∈ frontier F) (hd : dist z x ≤ r/4) :
    (N:ℝ)*dx.real ((F ∆ below z v) ∩ ball x r) ≤ dx.real (ball x (2*r)) := by
  have mh : MeasurableSet (below z v) :=
    (isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const).measurableSet
  refine pack_strip (z := z) hr he hn sl.unit ((h.symmDiff mh).inter measurableSet_ball)
    inter_subset_right ?_
  rintro y ⟨hy,hb⟩
  have hu := abs_le.mp (sl.edge hz (by linarith))
  rw [abs_le]
  rcases hy with ⟨hf,hg⟩ | ⟨hg,hf⟩
  · have hi := sl.inside y (ball_subset_closedBall hb) (subset_closure hf)
    have hpos : 0 < ⟪v,y-z⟫ := not_le.mp hg
    simp only [inner_sub_right] at hi hu hpos ⊢
    constructor <;> linarith [mul_pos he hr]
  have hi := sl.outside y (ball_subset_closedBall hb) (subset_closure (show y ∈ Fᶜ from hf))
  have hneg : ⟪v,y-z⟫ ≤ 0 := hg
  simp only [inner_sub_right] at hi hu hneg ⊢
  constructor <;> linarith [mul_pos he hr]

end Maggi.Water
