import Maggi.Push
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ : Measure E} [IsLocallyFiniteMeasure μ]
  {ν X : E → E} {A F : Set E} {x : E} {r : ℝ}
variable [dx.IsAddHaarMeasure]

omit [IsLocallyFiniteMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem total_lt {W : E → E} {K : Set E} (hk : MeasurableSet K)
    (hi : IntegrableOn W K μ) : total μ W K < ⊤ := by
  rw [total,withDensity_apply _ hk]
  simpa only [HasFiniteIntegral,← ofReal_norm_eq_enorm] using hi.hasFiniteIntegral

namespace Motion
variable {t : ℝ} (a : Motion X t)

include a in
theorem represented (h : Represents dx A F μ ν) (ho : IsOpen A)
    (hs : tsupport X ⊆ ball x r) (ha : closedBall x r ⊆ A) :
    ∃ (σ : Measure E) (η : E → E), IsLocallyFiniteMeasure σ ∧
        Represents dx A (flow X t '' F) σ η ∧ areaPath μ ν X x r t = σ.real (ball x r) := by
  let W := fun y => cof (fderiv ℝ X y) t (ν y)
  let σ := (total μ W).map a.e
  let η := direction W ∘ a.e.symm
  have he := a.e.isClosedEmbedding.measurableEmbedding
  have ev : Continuous (Function.uncurry (fun (B : EndR E) (u : E) => B u)) := by
    unfold Function.uncurry; fun_prop
  have hw : AEStronglyMeasurable W μ :=
    ev.comp_aestronglyMeasurable₂ a.cof_cont.aestronglyMeasurable h.measurable
  have pl := total_polar hw
  have eq : η ∘ a.e = direction W := by ext y; simp [η]
  have finite : IsLocallyFiniteMeasure σ := by
    constructor
    intro z
    refine ⟨closedBall z 1,closedBall_mem_nhds z one_pos,?_⟩
    unfold σ
    rw [Measure.map_apply he.measurable measurableSet_closedBall]
    apply total_lt (measurableSet_closedBall.preimage he.measurable)
    have hk := a.e.isClosedEmbedding.isCompact_preimage (isCompact_closedBall z 1)
    refine Integrable.mono' (a.cof_cont.norm.continuousOn.integrableOn_compact hk)
      hw.restrict ?_
    filter_upwards [ae_restrict_of_ae h.unit] with y hy
    exact ((cof (fderiv ℝ X y) t).le_opNorm (ν y)).trans (by simp [hy])
  have pm : Polar σ η := by
    constructor
    · exact he.aestronglyMeasurable_map_iff.mpr (eq.symm ▸ pl.measurable)
    unfold σ
    rw [he.ae_map_iff]
    simpa [η] using pl.unit
  refine ⟨σ,η,finite,?_,?_⟩
  · rw [← a.eq]
    refine ⟨pm,he.measurableSet_image' h.measurableSet,?_⟩
    intro Y hc cs sy
    have sub := hs.trans (ball_subset_closedBall.trans ha)
    have hh := a.flux h ho sub hc cs sy
    unfold σ
    rw [he.integral_map]
    simp only [η,Function.comp_apply,a.e.symm_apply_apply]
    exact hh.trans (total_flux hw (Y ∘ a.e)).symm
  unfold σ
  rw [measureReal_def,Measure.map_apply he.measurable measurableSet_ball,
    a.preimage hs]
  exact (total_real hw measurableSet_ball).symm

end Motion
end Maggi.Water
