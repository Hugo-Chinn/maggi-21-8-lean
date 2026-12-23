import Maggi.BVTest
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ σ : Measure E}
  [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure σ] [dx.IsAddHaarMeasure]
  {K A F G H : Set E} {ν η X : E → E} {C : ℝ}


def patchCost (dx μ : Measure E) (ν X : E → E) (F G K : Set E) :=
  (∫ y in G, divergence X y ∂dx) - (∫ y in F, divergence X y ∂dx) +
    ∫ y in K, ⟪X y,ν y⟫ ∂μ

theorem repair (h : Represents dx A F μ ν) (hg : MeasurableSet G)
    (hk : IsCompact K) {B : Set E} (sub : K ⊆ B) (mb : MeasurableSet B) (fb : μ B ≠ ⊤)
    (bound : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X →
      ∀ b : ℝ, 0 ≤ b → (∀ y ∈ K, ‖X y‖ ≤ b) → patchCost dx μ ν X F G K ≤ C*b) :
    ∃ (ρ : Measure E) (ζ : E → E), IsLocallyFiniteMeasure ρ ∧
      Represents dx A G ρ ζ ∧ ρ.real B ≤ C + (μ.real B - μ.real K) := by
  classical
  let T := div_fun dx G - div_fun dx F + flux_fun h.toPolar K
  have bd (v : fields E) (b : ℝ) (hb : 0 ≤ b) (hx : ∀ x, ‖restrict_field K v x‖ ≤ b) :
      T v ≤ C*b :=
    bound v.val (field_spec v).1 (field_spec v).2 b hb (fun x hy => hx ⟨x,hy⟩)
  have hc : 0 ≤ C := by simpa using bd 0 1 zero_le_one (by simp)
  obtain ⟨ρ,ζ,hρ,p,s,m,q⟩ := local_polar hk (restrict_field K) T hc bd
  let W := K.piecewise ζ ν
  have e : ζ =ᵐ[ρ] W := s.mono (fun _ hy => (piecewise_eq_of_mem _ _ _ hy).symm)
  have f : ν =ᵐ[μ.restrict Kᶜ] W :=
    (ae_restrict_mem hk.measurableSet.compl).mono
      (fun _ hy => by simp [W,show _ ∉ K from hy])
  haveI : IsLocallyFiniteMeasure (ρ + μ.restrict Kᶜ) := by
    constructor
    intro x
    refine ⟨closedBall x 1,closedBall_mem_nhds x one_pos,?_⟩
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,measure_closedBall_lt_top⟩
  refine ⟨ρ + μ.restrict Kᶜ,W,inferInstance,⟨⟨?_,?_⟩,hg,?_⟩,?_⟩
  · exact (p.measurable.congr e).add_measure (h.measurable.restrict.congr f)
  · rw [ae_add_measure_iff]
    exact ⟨(e.and p.unit).mono (fun _ he => he.1 ▸ he.2),
      (f.and (ae_restrict_of_ae h.unit)).mono (fun _ he => he.1 ▸ he.2)⟩
  · intro X hx hs ha
    have g := q ⟨X,hx,hs⟩ X (fun _ => rfl)
    change patchCost dx μ ν X F G K = _ at g
    unfold patchCost at g
    have a : (fun y => ⟪X y,ζ y⟫) =ᵐ[ρ] fun y => ⟪X y,W y⟫ :=
      e.mono (fun x he => congrArg (fun z => ⟪X x,z⟫) he)
    have b : (fun y => ⟪X y,ν y⟫) =ᵐ[μ.restrict Kᶜ] fun y => ⟪X y,W y⟫ :=
      f.mono (fun x he => congrArg (fun z => ⟪X x,z⟫) he)
    have hi := normal_int h.toPolar hx.continuous hs
    rw [integral_add_measure ((normal_int p hx.continuous hs).congr a) (hi.integrableOn.congr b),
      ← integral_congr_ae a,← integral_congr_ae b]
    have eq : (∫ y in F, divergence X y ∂dx) = _ := h.gaussGreen X hx hs ha
    change (∫ y in G, divergence X y ∂dx) = _
    linarith only [g,eq,integral_add_compl hk.measurableSet hi]
  have fin : μ.restrict Kᶜ B ≠ ⊤ := ne_top_of_le_ne_top fb (Measure.restrict_le_self _)
  rw [measureReal_add_apply (measure_ne_top _ _) fin]
  rw [measureReal_restrict_apply mb,← diff_eq,measureReal_diff sub hk.measurableSet fb]
  exact add_le_add_right ((measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans m) _

end Maggi.Water
