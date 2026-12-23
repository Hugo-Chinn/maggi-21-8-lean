import Maggi.LocalDual
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

theorem local_polar {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set E} (hk : IsCompact K)
    (i : V →ₗ[ℝ] C(↥K,E)) (T : V →ₗ[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ v b, 0 ≤ b → (∀ x, ‖i v x‖ ≤ b) → T v ≤ C*b) :
    ∃ (ρ : Measure E) (ζ : E → E), IsFiniteMeasure ρ ∧ Polar ρ ζ ∧
      (∀ᵐ x ∂ρ, x ∈ K) ∧ ρ.real univ ≤ C ∧
      ∀ (v : V) (X : E → E), (∀ x : K, X x = i v x) → T v = ∫ x, ⟪X x,ζ x⟫ ∂ρ := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  obtain ⟨μ,hμ,hm,ht⟩ := scalar_mass i T hc hb
  let j := (ContinuousMap.toLp 2 μ ℝ (E := E)).toLinearMap.comp i
  have eq (v : V) : ⇑(j v) =ᵐ[μ] ⇑(i v) := ContinuousMap.coeFn_toLp μ (i v)
  obtain ⟨w,hw,hw',hv⟩ := hilbert_flux j T (fun v => (ht v).trans_eq
    (integral_congr_ae ((eq v).symm.mono fun _ h => congrArg norm h)))
  let σ := μ.map (Subtype.val : K → E)
  have he := MeasurableEmbedding.subtype_coe hk.measurableSet
  let W := Function.extend (Subtype.val : K → E) w (fun _ => 0)
  have e (x : K) : W x = w x := he.injective.extend_apply _ _ _
  have hi : Integrable W σ := he.integrable_map_iff.mpr (by
    rwa [show W ∘ (Subtype.val : K → E) = w from funext e])
  haveI : IsFiniteMeasure (total σ W) :=
    ⟨total_lt MeasurableSet.univ (integrableOn_univ.mpr hi)⟩
  refine ⟨total σ W,direction W,inferInstance,total_polar hi.aestronglyMeasurable,?_,?_,?_⟩
  · exact (withDensity_absolutelyContinuous _ _).ae_le
      (show ∀ᵐ x ∂σ, x ∈ K from he.ae_map_iff.mpr (Eventually.of_forall fun x => x.property))
  · rw [total_real hi.aestronglyMeasurable MeasurableSet.univ,setIntegral_univ]
    unfold σ
    rw [he.integral_map]
    simpa only [e] using hw'.trans hm
  intro v X hx
  rw [total_flux hi.aestronglyMeasurable,hv]
  unfold σ
  rw [he.integral_map]
  apply integral_congr_ae
  filter_upwards [eq v] with x h
  rw [h,hx,e]

end Maggi.Water
