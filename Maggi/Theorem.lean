import Maggi.Frame

open Filter Metric Set MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section
namespace Maggi

variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Remaining geometric statement. On a boundary neighborhood made of
reduced points one must find arbitrarily small patches projecting onto
an open set, and a nearby normal perpendicular to each chord.
No parametrization, derivative or Hölder estimate is part of this input. -/
def Sheets (S : Set E) (N : E → E) (D : Set E) (B : Type*)
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r → ball x.val r ∩ S ⊆ D →
    ∃ T ∈ 𝓝 x, ∃ f : Frame (N x.val) B,
      (∀ y : ↥(T : Set S), y.val.val ∈ ball x.val r) ∧
      IsOpen (range (fun y : ↥(T : Set S) => f.P y.val.val)) ∧
      ∀ y z : ↥(T : Set S), ∃ w : ↥(T : Set S), dist y w ≤ 2 * dist y z ∧
        ⟪N w.val.val,z.val.val-y.val.val⟫ = 0

/-- A graph over an actual horizontal plane in the ambient space. -/
def AdaptedGraph {S : Set E} (x : S) (v : E) (γ : ℝ) (B : Type*)
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] : Prop :=
  ∃ T ∈ 𝓝 x, ∃ (f : Frame v B) (u : B → ℝ),
    let P := fun y : ↥(T : Set S) => f.P y.val.val
    IsOpen (range P) ∧ (∀ y, u (P y) = ⟪v,y.val.val⟫) ∧ GraphRegular u (range P) γ

set_option maxHeartbeats 900000 in
theorem chart_of_normals {S D : Set E} {N : E → E} {x : S} {R C γ : ℝ}
    (sheet : Sheets S N D B) (hunit : ∀ y ∈ D, ‖N y‖ = 1)
    (hR : 0 < R) (hC : 0 ≤ C) (hg : 0 < γ) (inc : ball x.val R ∩ S ⊆ D)
    (hn : ∀ y ∈ ball x.val R ∩ S, ∀ z ∈ ball x.val R ∩ S,
      dist (N y) (N z) ≤ C * dist y z ^ γ) :
    AdaptedGraph x (N x.val) γ B := by
  have ht : Tendsto (fun r : ℝ => C*r^γ) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hg.ne'] using
      ((Real.continuousAt_rpow_const 0 γ (Or.inr hg.le)).tendsto.const_mul C)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))
  let r := min R (min δ (1/2))
  have hr : 0 < r := by unfold r; positivity
  have incl : ball x.val r ∩ S ⊆ ball x.val R ∩ S :=
    fun _ hy => ⟨ball_subset_ball (min_le_left _ _) hy.1,hy.2⟩
  obtain ⟨T,hT,f,small,hop,chord⟩ := sheet x r hr (incl.trans inc)
  let a := fun y : T => y.val.val
  let n := N ∘ a
  let P := f.P ∘ a
  let H := fun y => ⟪N x.val,a y⟫
  have hmem (y : T) : a y ∈ ball x.val R ∩ S := incl ⟨small y,y.val.property⟩
  have near (y : T) : dist (a y) x.val < min δ (1/2) :=
    (mem_ball.mp (small y)).trans_le (min_le_right _ _)
  have close (y : T) : dist (n y) (N x.val) ≤ 1/2 := by
    refine (hn _ (hmem y) _ ⟨mem_ball_self hR,x.property⟩).trans (hδ' ?_).le
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
    exact (near y).trans_le (min_le_left _ _)
  have sep (y z : T) : dist y z ≤ 2 * dist (P y) (P z) := by
    obtain ⟨w,_,hw⟩ := chord y z
    exact f.separation (close w) hw
  have g : ConeData n P H := {
    small := by
      intro y z
      have hy := (near y).trans_le (min_le_right _ _)
      have hz := (near z).trans_le (min_le_right _ _)
      exact (dist_triangle_right (a y) (a z) x.val).trans (by linarith)
    baseOpen := hop
    separation := sep
    slope := f.slope
    L := 6
    hL := by norm_num
    slopeLip := fun y z => f.slope_lip (f.vertical (close y)) (f.vertical (close z))
      (hunit _ (inc (hmem z)))
    cone := by
      intro y z ω hω osc
      obtain ⟨w,hw,orth⟩ := chord y z
      have hw' : dist y w ≤ 4 * dist (P z) (P y) := by
        rw [dist_comm (P z)]
        linarith [sep y z]
      exact f.remainder (f.vertical (close y)) orth (osc w hw') hω (sep y z)
  }
  haveI : Nonempty T := ⟨⟨x,mem_of_mem_nhds hT⟩⟩
  obtain ⟨u,hu,hu'⟩ := graph_of_cones hg hC g
    (fun y z _ => hn _ (hmem y) _ (hmem z))
  exact ⟨T,hT,f,u,hop,hu,hu'⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [dx.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ] [μ.OuterRegular]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

/-- Conditional 21.8 with all remaining analytic and geometric inputs visible.
The dimension restriction on the base is explicit in the choice of EuclideanSpace. -/
theorem Minimizer.conditional_21_8 (h : Minimizer dx A F μ ν Λ r₀)
    (dim : Module.finrank ℝ E = m+1) (hm : 0 < m)
    (c : Cuts dx A F μ m)
    (imp : Improvement μ ν m Λ (A ∩ frontier F))
    (sheet : Sheets (A ∩ frontier F) (normal μ ν) (reducedBoundary μ ν) (EuclideanSpace ℝ (Fin m))) :
    (A ∩ reducedBoundary μ ν ⊆ A ∩ frontier F) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∀ x : ↥(A ∩ frontier F),
      x.val ∈ reducedBoundary μ ν →
        AdaptedGraph x (normal μ ν x.val) γ (EuclideanSpace ℝ (Fin m))) ∧
    IsOpen {x : ↥(A ∩ frontier F) | x.val ∈ reducedBoundary μ ν} ∧
    μH[(m:ℝ)] ((A ∩ frontier F) \ reducedBoundary μ ν) = 0 := by
  rw [h.toPolar.reduced_eq] at sheet ⊢
  have hq : (0:ℝ) < 1/4 := by norm_num
  have hq1 : (1:ℝ)/4 < 1/2 := by norm_num
  refine ⟨fun _ hx => ⟨hx.1,h.boundary hx.1 hx.2⟩, ?_,
    h.relatively_open c dim hm hq hq1 (imp.decay h.hΛ hq1),h.singular_null c hm⟩
  intro γ hg hg1 x hx
  obtain ⟨R,C,hR,hC,inc,hn⟩ :=
    h.normals c dim hm hg hg1 (imp.decay h.hΛ hg1) (x := x.val) ⟨x.property.1,hx⟩
  exact chart_of_normals sheet (fun y hy => by simpa using (normal_spec hy).1) hR hC hg inc hn

end Maggi
