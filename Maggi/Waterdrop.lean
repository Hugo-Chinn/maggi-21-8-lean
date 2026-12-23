import Maggi.Transfer

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [μ.OuterRegular]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

/-- Waterdrop reduction. No input asserting graph parametrization, chord
orthogonality, tilt improvement or relative isoperimetry is used. -/
theorem conditional_21_8 (h : Minimizer dx A F μ ν Λ r₀)
    (dim : Module.finrank ℝ E = m+1)
    (flat : TangentLaw μ ν A F) (d : Estimates μ ν A F Λ m) :
    (A ∩ reducedBoundary μ ν ⊆ A ∩ frontier F) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∀ x : ↥(A ∩ frontier F),
      x.val ∈ reducedBoundary μ ν →
        AdaptedGraph x (normal μ ν x.val) γ (EuclideanSpace ℝ (Fin m))) ∧
    IsOpen {x : ↥(A ∩ frontier F) | x.val ∈ reducedBoundary μ ν} ∧
    μH[(m:ℝ)] ((A ∩ frontier F) \ reducedBoundary μ ν) = 0 := by
  refine ⟨?_,?_,?_,d.singular h⟩
  · rw [h.toPolar.reduced_eq]
    exact fun _ hx => ⟨hx.1,h.boundary hx.1 hx.2⟩
  · rw [h.toPolar.reduced_eq]
    intro γ hg hg1 x hx
    obtain ⟨U,hU,⟨s⟩⟩ := d.step h x.property hg hg1
    obtain ⟨R,hR,hA,⟨g⟩,_⟩ := patch h flat ⟨x.property.1,hx⟩ hg hg1 hU s
    obtain ⟨f,onto⟩ := coordinates dim g.init.unit
    exact g.graph f hR hg hA x.property onto
  rw [h.toPolar.reduced_eq]
  apply Metric.isOpen_iff.mpr
  intro x hx
  have hg : (0:ℝ) < 1/4 := by norm_num
  have hg1 : (1:ℝ)/4 < 1/2 := by norm_num
  obtain ⟨U,hU,⟨s⟩⟩ := d.step h x.property hg hg1
  obtain ⟨R,hR,_,_,inc⟩ := patch h flat (x := x.val) ⟨x.property.1,hx⟩ hg hg1 hU s
  exact ⟨R/2,half_pos hR,fun y hy => inc ⟨hy,y.property.2⟩⟩

end Maggi.Water
