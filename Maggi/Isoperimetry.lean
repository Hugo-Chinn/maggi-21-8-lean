import Maggi.Count

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure] [Nontrivial E]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}


omit [Nontrivial E] in
theorem phase_half (dx : Measure E) [dx.IsAddHaarMeasure] (hf : MeasurableSet F) (x : E) (r : ℝ) :
    2*phase dx F x r ≤ dx.real (ball x r) := by
  have eq := measureReal_union (μ := dx)
    (show Disjoint (F ∩ ball x r) (Fᶜ ∩ ball x r) from
      disjoint_left.mpr fun _ ha hb => hb.1 ha.1)
    (hf.compl.inter measurableSet_ball)
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  rw [show F ∩ ball x r ∪ Fᶜ ∩ ball x r = ball x r by tauto_set] at eq
  unfold phase
  linarith [min_le_left (dx.real (F ∩ ball x r)) (dx.real (Fᶜ ∩ ball x r)),
    min_le_right (dx.real (F ∩ ball x r)) (dx.real (Fᶜ ∩ ball x r))]

set_option maxHeartbeats 850000 in
/-- Relative isoperimetry by counting nearby opposite-phase pairs.
The small ball occupies twice the minority volume. -/
def iso_of_gauss (dim : Module.finrank ℝ E = m+1) (hm : 0 < m)
    (h : Represents dx A F μ ν) : Iso dx A F μ m := by
  let V := dx.real (ball (0:E) 1)
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos dx _ one_pos).ne' measure_ball_lt_top.ne
  let k := (2/V) ^ ((↑(m+1) : ℝ)⁻¹)
  have hk : 0 < k := by unfold k; positivity
  have eq : k^(m+1)*V = 2 := by
    unfold k
    rw [← Real.rpow_mul_natCast (by positivity),inv_mul_cancel₀ (by positivity),Real.rpow_one,
      div_mul_cancel₀ _ hv.ne']
  refine ⟨2^(m+1)*4*k,by positivity,?_⟩
  intro x _ r hr ha
  have hp : 0 ≤ phase dx F x r := le_min measureReal_nonneg measureReal_nonneg
  have nn : 0 ≤ phaseRadius m dx F x r := Real.rpow_nonneg hp _
  rcases nn.eq_or_lt with hz|pos
  · rw [← hz,zero_pow hm.ne']
    exact mul_nonneg (by positivity) measureReal_nonneg
  let s := k * phaseRadius m dx F x r
  have hs : 0 < s := mul_pos hk pos
  have size : s^(m+1)*V = 2*phase dx F x r := by
    unfold s
    rw [mul_pow,phase_pow,mul_right_comm,eq]
  have le : s ≤ r := by
    have hh := phase_half dx h.measurableSet x r
    rw [volume_ball dx dim _ hr.le,← size] at hh
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) hr.le (le_of_mul_le_mul_right hh hv)
  have hh := count_phase dim h ha hs le size
  rw [volume_ball dx dim _ (by positivity),mul_pow] at hh
  have volume : 2^(m+1)*s^(m+1)*V = 2^(m+1)*(2*phase dx F x r) := by
    rw [mul_assoc,size]
  change phase dx F x r * phase dx F x r ≤
    (2:ℝ)^(m+1)*s^(m+1)*V * (2*s*μ.real (closedBall x r)) at hh
  rw [volume] at hh
  have posV : 0 < phase dx F x r := by rw [← phase_pow (m := m)]; positivity
  apply le_of_mul_le_mul_left _ pos
  apply le_of_mul_le_mul_left _ posV
  rw [← pow_succ',phase_pow]
  exact hh.trans (le_of_eq (by unfold s; ring))

end Maggi.Water
