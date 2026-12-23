import Maggi.Reduction
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure] [Nontrivial E]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

theorem volume_ball (dx : Measure E) [dx.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = m+1) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    dx.real (ball x r) = r^(m+1) * dx.real (ball 0 1) := by
  rw [measureReal_def,dx.addHaar_ball x hr,dim,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- Uniform lower volume even at points in the closure of one phase. -/
theorem closure_volume (h : Minimizer dx A F μ ν Λ r₀) (hm : 0 < m)
    (dim : Module.finrank ℝ E = m+1) (c : Cuts dx A F μ m) :
    ∃ D : ℝ, 0 < D ∧ ∀ G : Set E, G = F ∨ G = Fᶜ →
      ∀ y ∈ closure G, ∀ s : ℝ, 0 < s → s < r₀ → closedBall y s ⊆ A →
        D*s^(m+1) ≤ dx.real (G ∩ ball y s) := by
  let K := 4 * 2^m * (c.I*(c.J+1)) + 1
  have hi := c.hI
  have hj := c.hJ
  have hk : 0 < K := by unfold K; positivity
  have hv : 0 < dx.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos dx _ one_pos).ne' measure_ball_lt_top.ne
  refine ⟨min ((2*K)⁻¹^(m+1)) ((1/2:ℝ)^(m+1)*dx.real (ball 0 1)),by positivity,?_⟩
  intro G hg y hy s hs hs₀ ha
  by_cases hb' : ball y (s/2) ⊆ G
  · have le := measureReal_mono (show ball y (s/2) ⊆ G ∩ ball y s from
      subset_inter hb' (ball_subset_ball (half_lt_self hs).le)) (μ := dx)
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    rw [volume_ball dx dim y (half_pos hs).le] at le
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (le_of_eq_of_le ?_ le)
    rw [div_pow,div_pow,one_pow]
    ring
  obtain ⟨z,hz,hzg⟩ := not_subset.mp hb'
  obtain ⟨u,hu,huG⟩ := crossing (convex_ball y (s/2)).isPreconnected
    (mem_ball_self (half_pos hs)) hz hy (subset_closure (show z ∈ Gᶜ from hzg))
  have inc : closedBall u (s/2) ⊆ ball y s := by
    intro w hw
    exact mem_ball.mpr (by linarith [mem_ball.mp hu,mem_closedBall.mp hw,dist_triangle w u y])
  have huA := ha (ball_subset_closedBall (ball_subset_ball (half_lt_self hs).le hu))
  have huF : u ∈ frontier F := by rcases hg with rfl | rfl <;> simpa using huG
  have low := c.phase_lower h hm ⟨huA,huF⟩ (half_pos hs) ((half_lt_self hs).trans hs₀)
    (inc.trans (ball_subset_closedBall.trans ha))
  have nn : 0 ≤ phaseRadius m dx F u (s/2) :=
    Real.rpow_nonneg (le_min measureReal_nonneg measureReal_nonneg) _
  have low' : (2*K)⁻¹*s ≤ phaseRadius m dx F u (s/2) := by
    rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    unfold K
    nlinarith only [low,nn]
  have hh := pow_le_pow_left₀ (by positivity) low' (m+1)
  rw [mul_pow,phase_pow] at hh
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (hh.trans ?_)
  have ht : phase dx F u (s/2) ≤ dx.real (G ∩ ball u (s/2)) := by
    rcases hg with rfl | rfl
    · exact min_le_left _ _
    exact min_le_right _ _
  exact ht.trans (measureReal_mono (inter_subset_inter_right _ (ball_subset_closedBall.trans inc))
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne)

end Maggi.Water
