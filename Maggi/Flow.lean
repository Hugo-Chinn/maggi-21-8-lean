import Maggi.Variation

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped symmDiff
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} {ν : E → E} {A F : Set E} {Λ r₀ : ℝ}
  {x : E} {r : ℝ}

/-- Negative-time perturbations give the upper first variation bound. -/
def flow (X : E → E) (t : ℝ) (y : E) := y - t • X y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem local_change {X : E → E} {t : ℝ} (hi : Function.Injective (flow X t)) :
    closure (F ∆ (flow X t '' F)) ⊆ tsupport X := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  have h0 : X y = 0 := by
    by_contra h
    exact hn (subset_tsupport X h)
  have fixed : flow X t y = y := by simp [flow,h0]
  rcases hy with ⟨hf,hn'⟩ | ⟨⟨z,hz,hzy⟩,hn'⟩
  · exact hn' ⟨y,hf,fixed⟩
  · exact hn' (hi (hzy.trans fixed.symm) ▸ hz)

/-- BV transport estimates proved in Maggi.Water.transport_of_green.
No minimization inequality is included here. -/
def Transport (dx : Measure E) (A F : Set E) (μ : Measure E) (ν : E → E) : Prop :=
  ∀ x : E, ∀ r : ℝ, 0 < r → closedBall x r ⊆ A →
    ∀ X : E → E, ContDiff ℝ 1 X → tsupport X ⊆ ball x r →
      IntegrableOn (fun y => divP (ν y) (fderiv ℝ X y)) (closedBall x r) μ ∧
      ∃ P : ℝ → ℝ, P 0 = μ.real (ball x r) ∧
        HasDerivAt P (-(∫ y in closedBall x r, divP (ν y) (fderiv ℝ X y) ∂μ)) 0 ∧
        (∀ᶠ t : ℝ in 𝓝[>] 0, Function.Injective (flow X t) ∧
          ∃ (σ : Measure E) (η : E → E), IsLocallyFiniteMeasure σ ∧
            Represents dx A (flow X t '' F) σ η ∧ P t = σ.real (ball x r)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
          dx.real (F ∆ (flow X t '' F)) ≤ t*((∫ y in closedBall x r, ‖X y‖ ∂μ)+ε)

theorem first_variation [IsLocallyFiniteMeasure dx]
    (h : Minimizer dx A F μ ν Λ r₀) (tr : Transport dx A F μ ν)
    (hr : 0 < r) (hr' : r < r₀) (ha : closedBall x r ⊆ A) :
    Variation μ ν x r Λ := by
  intro X hc hs
  obtain ⟨hint,P,h0,hd,hp,hv⟩ := tr x r hr ha X hc hs
  refine ⟨hint,?_⟩
  let J := ∫ y in closedBall x r, ‖X y‖ ∂μ
  let I := ∫ y in closedBall x r, divP (ν y) (fderiv ℝ X y) ∂μ
  have estimate (ε : ℝ) (he : 0 < ε) : I ≤ Λ*(J+ε) := by
    suffices -(Λ*(J+ε)) ≤ -I by linarith
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [hp,hv ε he,self_mem_nhdsWithin] with t ht ht' ht0
    obtain ⟨hi,σ,η,hσ,rep,eq⟩ := ht
    have cmp := h.real_compare hr hr' ha rep ((local_change hi).trans hs)
    rw [smul_eq_mul,zero_add,eq,h0,le_inv_mul_iff₀ (mem_Ioi.mp ht0)]
    unfold J
    linarith only [cmp,mul_le_mul_of_nonneg_left ht' h.hΛ]
  have limit : Tendsto (fun ε : ℝ => Λ*(J+ε)) (𝓝[>] 0) (𝓝 (Λ*J)) := by
    simpa using ((tendsto_const_nhds (x:=J)).add
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        (tendsto_id : Tendsto _ (𝓝 (0:ℝ)) _))).const_mul Λ
  exact ge_of_tendsto limit (Eventually.mono self_mem_nhdsWithin (fun ε he => estimate ε he))

end Maggi.Water
