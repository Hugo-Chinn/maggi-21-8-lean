import Maggi.LocalAgreement
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ σ : Measure E} [dx.IsAddHaarMeasure]
  [IsFiniteMeasure μ] [IsFiniteMeasure σ] {F A U V : Set E} {x : E}
  {ν η : E → E} {r Λ r₀ : ℝ} {m : ℕ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem lift_chart {S T : Set E} (inc : S ⊆ T) (x : T) (p : S) (eq : x.val = p.val)
    (hs : ∀ᶠ z : T in 𝓝 x, z.val ∈ S) {γ : ℝ} {v : E}
    (h : AdaptedGraph p v γ (EuclideanSpace ℝ (Fin m))) :
    AdaptedGraph x v γ (EuclideanSpace ℝ (Fin m)) := by
  obtain ⟨D,hd,f,u,ho,he,hg⟩ := h
  let B : Set T := {z | ∃ y ∈ D, z.val = y.val}
  have hb : B ∈ 𝓝 x := by
    obtain ⟨d,hd',sub⟩ := Metric.mem_nhds_iff.mp hd
    filter_upwards [hs,ball_mem_nhds x hd'] with z hz hzx
    refine ⟨⟨z.val,hz⟩,sub ?_,rfl⟩
    rw [mem_ball,Subtype.dist_eq,← eq]
    exact hzx
  have same : range (fun y : B => f.P y.val.val) = range (fun y : D => f.P y.val.val) := by
    ext z
    constructor
    · rintro ⟨⟨y,p',hp,hy⟩,rfl⟩
      exact ⟨⟨p',hp⟩,congrArg f.P hy.symm⟩
    rintro ⟨y,rfl⟩
    exact ⟨⟨⟨y.val.val,inc y.val.property⟩,y.val,y.property,rfl⟩,rfl⟩
  refine ⟨B,hb,f,u,?_,?_,?_⟩
  · rwa [same]
  · rintro ⟨y,z,hz,hy⟩
    change u (f.P y.val) = ⟪v,y.val⟫
    rw [hy]
    exact he ⟨z,hz⟩
  rwa [same]

theorem local_patch (h : SupMinimizer dx A F Λ r₀) (hx : x ∈ A) :
    ∃ (U : Set E) (μ : Measure E) (ν : E → E), IsOpen U ∧ x ∈ U ∧ U ⊆ A ∧
      IsFiniteMeasure μ ∧ Minimizer dx U F μ ν Λ r₀ := by
  obtain ⟨b,hb,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.openA.mem_nhds hx)
  have eq : closure (ball x b) ⊆ closedBall x b :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  obtain ⟨ρ,ζ,finite,q,_⟩ := h.toMinimizer isOpen_ball
    ((isCompact_closedBall x b).of_isClosed_subset isClosed_closure eq) (eq.trans sub)
  exact ⟨_,ρ,ζ,isOpen_ball,mem_ball_self hb,ball_subset_closedBall.trans sub,finite,q⟩

end Maggi.Water
