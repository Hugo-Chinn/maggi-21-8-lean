import Maggi.Plane
import Maggi.Calibration

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure] [Nontrivial E]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

open scoped symmDiff
set_option maxHeartbeats 1000000 in
theorem single (dim : Module.finrank ℝ E = m+1)
    (h : Minimizer dx A F μ ν Λ r₀) (gl : Glue dx A) (p : Planes dx A m)
    {τ : ℝ} (ht : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : E) (r e : ℝ), 0 < r → r < r₀ → closedBall x r ⊆ A →
      0 < e → e ≤ ε → ∀ v, Slab F x r e v →
      ∀ z ∈ frontier F, dist z x ≤ r/4 → |(p.c/r^m)*mass μ x r (pos x r z)-1| ≤ τ := by
  let V := (2:ℝ)^(m+1)*dx.real (ball (0:E) 1)
  have hc := p.hc
  have hv : 0 ≤ V := mul_nonneg (by positivity) measureReal_nonneg
  obtain ⟨N,hN⟩ := exists_nat_gt (p.c*5*V/τ)
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  refine ⟨1/(5*N),by positivity,?_⟩
  intro x r e hr hr' ha he he' v sl z hz hd
  have ne : (N:ℝ)*(5*e) ≤ 1 := by
    linarith [(le_div_iff₀ (by positivity : (0:ℝ) < 5*N)).mp he']
  let S := (F ∆ below z v) ∩ ball x r
  have strip : (N:ℝ)*dx.real S ≤ V*r^(m+1) := by
    have hh := strip_volume dx hr he ne h.measurableSet sl hz hd
    rw [volume_ball dx dim _ (by positivity),mul_pow] at hh
    exact hh.trans (le_of_eq (by unfold V; ring))
  have bound : p.c*(5/r*dx.real S) ≤ τ*r^m := by
    apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)*r by positivity)
    calc
      _ = p.c*5*((N:ℝ)*dx.real S) := by field_simp; ring
      _ ≤ p.c*5*(V*r^(m+1)) := mul_le_mul_of_nonneg_left strip (by positivity)
      _ = p.c*5*V*r^(m+1) := by ring
      _ ≤ ((N:ℝ)*τ)*r^(m+1) :=
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ ht).mp hN).le (by positivity)
      _ = _ := by rw [pow_succ]; ring
  obtain ⟨σ,hσ,hH,ref⟩ := p.flat z v sl.unit
  obtain ⟨cp,bp,ts,lp⟩ := profile_bounds hr hd
  have u := gl.compare h hH hr hr' ha (by positivity : 0 < 4/r) cp bp ts lp
  have l := gl.flat_compare hH sl.unit h.toRepresents hr ha (by positivity : 0 < 4/r) cp bp ts lp
  rw [symmDiff_comm (below z v) F] at l
  rw [(recenter σ hr hd).2,← (recenter μ hr hd).1] at u l
  have m0 : 0 ≤ dx.real S := measureReal_nonneg
  have le : 4/r+Λ ≤ 5/r := by
    rw [div_add' _ _ _ hr.ne',div_le_div_iff_of_pos_right hr]
    linarith [(mul_le_mul_of_nonneg_left hr'.le h.hΛ).trans h.small]
  have le' : 4/r ≤ 5/r := by linarith [h.hΛ]
  have top := u.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right le m0))
  have bot := l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right le' m0))
  have hu := mul_le_mul_of_nonneg_left top hc.le
  have hl := mul_le_mul_of_nonneg_left bot hc.le
  rw [div_mul_eq_mul_div,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    linarith only [hl,bound,ref r hr]
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [hu,bound,ref r hr]

end Maggi.Water
