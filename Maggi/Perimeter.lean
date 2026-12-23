import Maggi.Balls

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal symmDiff

noncomputable section
namespace Maggi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {dx μ : Measure E} {A F : Set E} {ν : E → E} {Λ r₀ : ℝ}

/-- Locally finite measures on the ambient space, with the Gauss-Green
identity and comparison imposed inside A. dx is the reference volume. -/
structure Minimizer (dx : Measure E) (A F : Set E) (μ : Measure E) (ν : E → E)
    (Λ r₀ : ℝ) : Prop extends Represents dx A F μ ν where
  openA : IsOpen A
  hΛ : 0 ≤ Λ
  hr : 0 < r₀
  small : Λ*r₀ ≤ 1
  normalized : ∀ x ∈ A, x ∈ frontier F ↔ ∀ r : ℝ, 0 < r → μ (ball x r) ≠ 0
  compare : ∀ x : E, ∀ r : ℝ, 0 < r → r < r₀ → closedBall x r ⊆ A →
    ∀ (G : Set E) (σ : Measure E) (η : E → E), IsLocallyFiniteMeasure σ →
      Represents dx A G σ η → closure (F ∆ G) ⊆ ball x r →
      μ (ball x r) ≤ σ (ball x r) + ENNReal.ofReal Λ * dx (F ∆ G)

def competitors (dx : Measure E) (A F U : Set E) : Set ℝ≥0∞ :=
  {p | ∃ (G : Set E) (σ : Measure E) (η : E → E), IsLocallyFiniteMeasure σ ∧
    Represents dx A G σ η ∧ closure (F ∆ G) ⊆ U ∧ p = σ U}

namespace Minimizer
variable (h : Minimizer dx A F μ ν Λ r₀)
include h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem inf_le [IsLocallyFiniteMeasure μ] (U : Set E) :
    sInf (competitors dx A F U) ≤ μ U := by
  apply sInf_le
  exact ⟨F,μ,ν,inferInstance,h.toRepresents,by simp,rfl⟩

/-- The perimeter defect against all compactly supported competitors is O(r^n). -/
theorem defect [dx.IsAddHaarMeasure] [Nontrivial E] (x : E) {r : ℝ}
    (hr : 0 < r) (hr₀ : r < r₀) (hA : closedBall x r ⊆ A) :
    μ (ball x r) - sInf (competitors dx A F (ball x r)) ≤
      ENNReal.ofReal Λ * (ENNReal.ofReal (r ^ Module.finrank ℝ E) * dx (ball 0 1)) := by
  rw [← dx.addHaar_ball x hr.le, tsub_le_iff_right, add_comm, ← tsub_le_iff_right]
  apply le_sInf
  rintro _ ⟨G,σ,η,hσ,rep,inc,rfl⟩
  rw [tsub_le_iff_right]
  exact (h.compare x r hr hr₀ hA G σ η hσ rep inc).trans
    (add_le_add le_rfl (mul_le_mul_left' (measure_mono (subset_closure.trans inc)) _))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem boundary {x : E} (hx : x ∈ A) (hred : x ∈ reduced (avg μ ν)) :
    x ∈ frontier F := by
  exact (h.normalized x hx).mpr (reduced_support hred)

end Minimizer

/-- The same real-valued lower density estimate used for excess comparison
suffices to transfer perimeter nullity to Hausdorff nullity. -/
theorem Polar.singular [IsLocallyFiniteMeasure μ] [μ.OuterRegular] (p : Polar μ ν)
    {S : Set E} {m : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (lower : ∀ x ∈ S, ∀ᶠ t : ℝ in 𝓝[>] 0, t^m ≤ L * μ.real (closedBall x t)) :
    μH[(m : ℝ)] (S \ reduced (avg μ ν)) = 0 := by
  refine null_of_density (μ := μ) (K := ENNReal.ofReal (10^m * L)) (by positivity)
    ENNReal.ofReal_ne_top (measure_mono_null (fun _ hx => hx.2) p.concentrated) ?_
  intro x hx
  filter_upwards [lower x hx.1, self_mem_nhdsWithin] with t ht ht0
  rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (mul_nonneg (by norm_num) (mem_Ioi.mp ht0).le)]
  have bound : (10*t)^m ≤ 10^m*L*μ.real (closedBall x t) := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have h := ENNReal.ofReal_le_ofReal bound
  rwa [ENNReal.ofReal_mul (show (0:ℝ) ≤ 10^m*L by positivity), measureReal_def,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne] at h

end Maggi
