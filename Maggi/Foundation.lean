import Maggi.Multiplicity
import Maggi.Isoperimetry
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure] [Nontrivial E]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}


omit [IsLocallyFiniteMeasure μ] in
theorem cut_upper (dim : Module.finrank ℝ E = m+1) (h : Minimizer dx A F μ ν Λ r₀)
    (c : Cuts dx A F μ m) {x : E} (hx : x ∈ A ∩ frontier F) {s : ℝ} (hs : 0 < s)
    (hs' : 2*s < r₀) (ha : closedBall x (2*s) ⊆ A) :
    μ.real (closedBall x s) ≤
      ((1+c.J)*2^(m+1)*dx.real (ball (0:E) 1))*s^m := by
  have up := c.mass_bound h hx hs (show s < 2*s by linarith) hs' ha
  have ph : phase dx F x (2*s) ≤ dx.real (ball x (2*s)) :=
    (min_le_left _ _).trans (measureReal_mono inter_subset_right measure_ball_lt_top.ne)
  rw [volume_ball dx dim x (by positivity)] at ph
  have hp : 0 ≤ phase dx F x (2*s) := le_min measureReal_nonneg measureReal_nonneg
  have hΛ : Λ ≤ 1/s := (le_div_iff₀ hs).mpr
    ((mul_le_mul_of_nonneg_left (by linarith : s ≤ r₀) h.hΛ).trans h.small)
  rw [show 2*s-s=s by ring] at up
  refine up.trans ((add_le_add (mul_le_mul hΛ ph hp (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ph c.hJ) hs.le)).trans ?_)
  rw [mul_pow,pow_succ s]
  exact le_of_eq (by field_simp; ring)

def bounds_of_glue (dim : Module.finrank ℝ E = m+1) (h : Minimizer dx A F μ ν Λ r₀)
    (gl : Glue dx A) (c : Cuts dx A F μ m) (p : Planes dx A m) :
    MassBounds μ A F Λ m where
  c := p.c
  M := p.c*((1+c.J)*2^(m+1)*dx.real (ball (0:E) 1)) + 1
  hc := p.hc
  hM := by
    have := p.hc
    have := c.hJ
    have h₀ : 0 ≤ dx.real (ball (0:E) 1) := measureReal_nonneg
    positivity
  rough := by
    intro x hx
    obtain ⟨b,hb,inc⟩ := Metric.mem_nhds_iff.mp (h.openA.mem_nhds hx.1)
    have := h.hr
    refine ⟨min (b/4) (r₀/4),by positivity,?_⟩
    intro y hy s hs hs'
    have hb' := hs'.trans (min_le_left _ _)
    have hyx := (mem_ball.mp hy.1).trans_le (min_le_left _ _)
    have ha : closedBall y (2*s) ⊆ A := fun z hz =>
      inc (mem_ball.mpr (by linarith [mem_closedBall.mp hz,dist_triangle z y x]))
    have hh := cut_upper dim h c hy.2 hs (by linarith [hs'.trans (min_le_right _ _)]) ha
    rw [add_mul,one_mul,mul_assoc p.c]
    exact (mul_le_mul_of_nonneg_left hh p.hc.le).trans (le_add_of_nonneg_right (by positivity))
  plane := by
    intro x hx
    obtain ⟨b,hb,inc⟩ := Metric.mem_nhds_iff.mp (h.openA.mem_nhds hx.1)
    have := h.hr
    refine ⟨min (b/4) (r₀/4),by positivity,?_⟩
    intro τ hτ
    obtain ⟨ε,he,sharp⟩ := single dim h gl p hτ
    refine ⟨ε,he,?_⟩
    intro y hy r e hr hr' he' he'' _
    have hb' := hr'.trans (min_le_left _ _)
    have hyx := (mem_ball.mp hy.1).trans_le (min_le_left _ _)
    have ha : closedBall y r ⊆ A := fun z hz =>
      inc (mem_ball.mpr (by linarith [mem_closedBall.mp hz,dist_triangle z y x]))
    exact sharp y r e hr (by linarith [hr'.trans (min_le_right _ _)]) ha he' he''

/-- Reduction to first-order BV calculus and a
calculation for actual half-spaces. No hypothesis on blow-up or multiplicity. -/
theorem from_bv [μ.OuterRegular] (h : Minimizer dx A F μ ν Λ r₀)
    (dim : Module.finrank ℝ E = m+1) (hm : 0 < m)
    (tr : Transport dx A F μ ν) (gl : Glue dx A)
    (p : Planes dx A m) :
    (A ∩ reducedBoundary μ ν ⊆ A ∩ frontier F) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∀ x : ↥(A ∩ frontier F),
      x.val ∈ reducedBoundary μ ν →
        AdaptedGraph x (normal μ ν x.val) γ (EuclideanSpace ℝ (Fin m))) ∧
    IsOpen {x : ↥(A ∩ frontier F) | x.val ∈ reducedBoundary μ ν} ∧
    μH[(m:ℝ)] ((A ∩ frontier F) \ reducedBoundary μ ν) = 0 := by
  let cuts := gl.cuts h.toRepresents (iso_of_gauss dim hm h.toRepresents)
  exact from_transport h dim tr (tangent_of_cuts h dim hm cuts) (bounds_of_glue dim h gl cuts p)

end Maggi.Water
