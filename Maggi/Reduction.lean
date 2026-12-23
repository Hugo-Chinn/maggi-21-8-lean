import Maggi.Waterdrop
import Maggi.Seed

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure dx]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

/-- Two mass bounds. c is the reciprocal integral of the kernel on the
unit m-plane. Uniformity is local in the center and in the radius. -/
structure MassBounds (μ : Measure E) (A F : Set E) (Λ : ℝ) (m : ℕ) where
  c : ℝ
  M : ℝ
  hc : 0 < c
  hM : 0 < M
  rough : ∀ x ∈ A ∩ frontier F, ∃ b : ℝ, 0 < b ∧
    ∀ y ∈ ball x b ∩ (A ∩ frontier F), ∀ s : ℝ, 0 < s → s ≤ b →
      c*μ.real (closedBall y s) ≤ M*s^m
  plane : ∀ x ∈ A ∩ frontier F, ∃ b : ℝ, 0 < b ∧
    ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧
    ∀ y ∈ ball x b ∩ (A ∩ frontier F), ∀ r e : ℝ, 0 < r → r ≤ b → 0 < e → e ≤ ε →
    Λ*r ≤ e → ∀ v, Slab F y r e v →
    ∀ z ∈ frontier F, dist z y ≤ r/4 →
      |(c/r^m)*mass μ y r (pos y r z)-1| ≤ τ

namespace MassBounds
variable (d : MassBounds μ A F Λ m)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure μ] in
theorem density_one (law : TangentLaw μ ν A F)
    {z : E} (hz : z ∈ A ∩ frontier F) (hred : z ∈ reduced (avg μ ν)) :
    Tendsto (fun s : ℝ => d.c/s^m*mass μ z s 0) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨b,hb,sharp⟩ := d.plane z hz
  obtain ⟨w,hw,lim⟩ := hred
  rw [dist_zero_right] at hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨e,he,all⟩ := sharp _ (half_pos hε)
  have ht : Tendsto (fun r : ℝ => Λ*r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.const_mul Λ : Tendsto _ (𝓝 (0:ℝ)) _)
  filter_upwards [law z hz.1 w hw lim e he,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb),
    mem_nhdsWithin_of_mem_nhds (ht.eventually_lt_const he)] with s hs hp hb' hf
  have hsp := mem_Ioi.mp hp
  have ha := all z ⟨mem_ball_self hb,hz⟩ s e hsp (mem_Iio.mp hb').le he le_rfl
    hf.le w hs z hz.2 (by rw [dist_self]; positivity)
  rw [Real.dist_eq]
  simpa [pos] using ha.trans_lt (half_lt_self hε)

set_option maxHeartbeats 900000 in
def estimates (dim : Module.finrank ℝ E = m+1) (h : Minimizer dx A F μ ν Λ r₀)
    (tr : Transport dx A F μ ν) (law : TangentLaw μ ν A F) :
    Estimates μ ν A F Λ m where
  c := d.c
  M := d.M
  hc := d.hc
  hM := d.hM
  localBall := by
    intro x hx
    obtain ⟨a,ha,hA⟩ := Metric.mem_nhds_iff.mp (h.openA.mem_nhds hx.1)
    obtain ⟨b,hb,rough⟩ := d.rough x hx
    obtain ⟨k,hk,sharp⟩ := d.plane x hx
    let R := min (min (a/3) (b/3)) (min k (r₀/2))
    have hr₀ := h.hr
    have hR : 0 < R := by unfold R; positivity
    have hRa : R ≤ a/3 := (min_le_left _ _).trans (min_le_left _ _)
    have hRb : R ≤ b/3 := (min_le_left _ _).trans (min_le_right _ _)
    have hRk : R ≤ k := (min_le_right _ _).trans (min_le_left _ _)
    have hRr : R ≤ r₀/2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ball x R,ball_mem_nhds x hR,R,hR,?_,?_⟩
    · intro y hy r hr hrR
      have hd := mem_ball.mp hy.1
      have hAY : closedBall y r ⊆ A := by
        intro z hz
        exact hA (mem_ball.mpr (by linarith [dist_triangle z y x,mem_closedBall.mp hz]))
      have ub := rough y ⟨mem_ball.mpr (by linarith),hy.2⟩ r hr (by linarith)
      have ae : ∀ᵐ z ∂μ, z ∈ reduced (avg μ ν) := ae_iff.mpr h.toPolar.concentrated
      have mem (z : E) (hz : z ∈ reduced (avg μ ν)) (hdz : dist z y < r/2) :
          z ∈ A ∩ frontier F := by
        have hza := hAY (mem_closedBall.mpr (by linarith : dist z y ≤ r))
        exact ⟨hza,h.boundary hza hz⟩
      refine ⟨hAY,?_,balance_of_variation dim h.toPolar hr h.hΛ
        (div_pos d.hc (pow_pos hr m)) (seed_of_mass d.hc hr ?_)
        (first_variation h tr hr (by linarith) hAY) ?_⟩
      · rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ (pow_pos hr m)).mpr ub
      · filter_upwards [ae] with z hz using fun hd => d.density_one law (mem z hz hd) hz
      filter_upwards [ae] with z hz
      intro hdz t ht ht'
      have hs : r*(t/2) ≤ r := mul_le_of_le_one_right hr.le (by linarith)
      have hzb : z ∈ ball x b := mem_ball.mpr (by linarith [dist_triangle z y x])
      have hu := rough z ⟨hzb,mem z hz hdz⟩ (r*(t/2)) (by positivity) (by linarith)
      rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hr m)]
      refine hu.trans ?_
      rw [mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by nlinarith : r*(t/2) ≤ t*r) m) d.hM.le
    intro τ hτ
    obtain ⟨ε,hε,hh⟩ := sharp τ hτ
    refine ⟨ε,hε,?_⟩
    intro y hy r e hr hrR he hε' hf v sl z hz hd
    have ht := hh y ⟨ball_subset_ball hRk hy.1,hy.2⟩ r e hr (hrR.trans hRk) he hε'
      hf v sl z hz hd
    linarith [(abs_le.mp ht).2]

end MassBounds

/-- Intermediate reduction using a blow-up law and mass bounds. -/
theorem from_transport [μ.OuterRegular] (h : Minimizer dx A F μ ν Λ r₀)
    (dim : Module.finrank ℝ E = m+1)
    (tr : Transport dx A F μ ν) (law : TangentLaw μ ν A F)
    (bounds : MassBounds μ A F Λ m) :
    (A ∩ reducedBoundary μ ν ⊆ A ∩ frontier F) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∀ x : ↥(A ∩ frontier F),
      x.val ∈ reducedBoundary μ ν →
        AdaptedGraph x (normal μ ν x.val) γ (EuclideanSpace ℝ (Fin m))) ∧
    IsOpen {x : ↥(A ∩ frontier F) | x.val ∈ reducedBoundary μ ν} ∧
    μH[(m:ℝ)] ((A ∩ frontier F) \ reducedBoundary μ ν) = 0 :=
  conditional_21_8 h dim law (bounds.estimates dim h tr law)

end Maggi.Water
