import Maggi.GlobalChart
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ σ : Measure E} [dx.IsAddHaarMeasure]
  [IsFiniteMeasure μ] [IsFiniteMeasure σ] {F A U V : Set E} {x : E}
  {ν η : E → E} {r Λ r₀ : ℝ} {m : ℕ}

/-- Maggi 21.8 throughout A from supremum perimeter. The reduced boundary and normal
use the unique germs of averages, without a global ambient perimeter measure. -/
theorem theorem21_8_global (h : SupMinimizer dx A F Λ r₀)
    (dim : Module.finrank ℝ E = m+1) (hm : 0 < m) :
    (A ∩ supReduced dx F ⊆ A ∩ frontier F) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∀ x : ↥(A ∩ frontier F),
      x.val ∈ supReduced dx F →
        AdaptedGraph x (supNormal dx F x.val) γ (EuclideanSpace ℝ (Fin m))) ∧
    IsOpen {x : ↥(A ∩ frontier F) | x.val ∈ supReduced dx F} ∧
    μH[(m:ℝ)] ((A ∩ frontier F) \ supReduced dx F) = 0 := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · rintro x ⟨hx,hred⟩
    obtain ⟨U,ρ,ζ,ho,hU,_,fin,p⟩ := local_patch h hx
    have e := reduced_iff_local p.toRepresents (ho.mem_nhds hU)
    exact ⟨hx,((theorem21_8 p dim hm).1 ⟨hU,e.mp hred⟩).2⟩
  · intro γ hg hg' x hx
    obtain ⟨U,ρ,ζ,ho,hU,sub,fin,p⟩ := local_patch h x.property.1
    let z : ↥(U ∩ frontier F) := ⟨x.val,hU,x.property.2⟩
    have e := reduced_iff_local p.toRepresents (ho.mem_nhds hU)
    rw [normal_local p.toRepresents (ho.mem_nhds hU) hx]
    refine lift_chart (inter_subset_inter_left _ sub) x z rfl ?_
      ((theorem21_8 p dim hm).2.1 γ hg hg' z (e.mp hx))
    filter_upwards [(ho.preimage continuous_subtype_val).mem_nhds
      (show x ∈ Subtype.val ⁻¹' U from hU)] with y hy
    exact ⟨hy,y.property.2⟩
  · apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨U,ρ,ζ,ho,hU,_,fin,p⟩ := local_patch h x.property.1
    let z : ↥(U ∩ frontier F) := ⟨x.val,hU,x.property.2⟩
    have hz := (reduced_iff_local p.toRepresents (ho.mem_nhds hU)).mp hx
    obtain ⟨a,ha,inc⟩ := Metric.isOpen_iff.mp (theorem21_8 p dim hm).2.2.1 z hz
    obtain ⟨b,hb,ib⟩ := Metric.isOpen_iff.mp ho x.val hU
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro y hy
    have yU : y.val ∈ U := ib (ball_subset_ball (min_le_right a b) hy)
    exact (reduced_iff_local p.toRepresents (ho.mem_nhds yU)).mpr
      (inc (show (⟨y.val,yU,y.property.2⟩ : ↥(U ∩ frontier F)) ∈ ball z a from
        ball_subset_ball (min_le_left a b) hy))
  let D := (A ∩ frontier F) \ supReduced dx F
  have localNull (x : E) (hx : x ∈ D) :
      ∃ B ∈ 𝓝[D] x, μH[(m:ℝ)] B = 0 := by
    obtain ⟨U,ρ,ζ,ho,hU,_,fin,p⟩ := local_patch h hx.1.1
    refine ⟨U ∩ D,inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hU)) self_mem_nhdsWithin,?_⟩
    apply measure_mono_null _ (theorem21_8 p dim hm).2.2.2
    rintro y ⟨hy,⟨_,hF⟩,hn⟩
    exact ⟨⟨hy,hF⟩,fun hr => hn ((reduced_iff_local p.toRepresents (ho.mem_nhds hy)).mpr hr)⟩
  choose! B hb hn using localNull
  obtain ⟨I,sub,cnt,cov⟩ := TopologicalSpace.countable_cover_nhdsWithin hb
  exact measure_mono_null cov ((measure_biUnion_null_iff cnt).mpr fun i hi => hn i (sub hi))

end Maggi.Water
