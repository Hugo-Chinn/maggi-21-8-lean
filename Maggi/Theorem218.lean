import Maggi.Gluing

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

/-- Interior regularity in the distributional formulation of finite perimeter.
The test-field transport, BV gluing and half-space normalization are all derived. -/
theorem theorem21_8 (h : Minimizer dx A F μ ν Λ r₀)
    (dim : Module.finrank ℝ E = m+1) (hm : 0 < m) :
    (A ∩ reducedBoundary μ ν ⊆ A ∩ frontier F) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∀ x : ↥(A ∩ frontier F),
      x.val ∈ reducedBoundary μ ν →
        AdaptedGraph x (normal μ ν x.val) γ (EuclideanSpace ℝ (Fin m))) ∧
    IsOpen {x : ↥(A ∩ frontier F) | x.val ∈ reducedBoundary μ ν} ∧
    μH[(m:ℝ)] ((A ∩ frontier F) \ reducedBoundary μ ν) = 0 := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [dim]; omega)
  exact from_glue h dim hm (glue_of_haar dx A)

end Maggi.Water

