import Maggi.FlowCost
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


theorem from_glue [μ.OuterRegular] (h : Minimizer dx A F μ ν Λ r₀)
    (dim : Module.finrank ℝ E = m+1) (hm : 0 < m)
    (gl : Glue dx A) :
    (A ∩ reducedBoundary μ ν ⊆ A ∩ frontier F) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∀ x : ↥(A ∩ frontier F),
      x.val ∈ reducedBoundary μ ν →
        AdaptedGraph x (normal μ ν x.val) γ (EuclideanSpace ℝ (Fin m))) ∧
    IsOpen {x : ↥(A ∩ frontier F) | x.val ∈ reducedBoundary μ ν} ∧
    μH[(m:ℝ)] ((A ∩ frontier F) \ reducedBoundary μ ν) = 0 := by

  exact from_bv h dim hm (transport_of_green h.toRepresents h.openA) gl
    (planes_of_haar dx A dim)

end Maggi.Water
