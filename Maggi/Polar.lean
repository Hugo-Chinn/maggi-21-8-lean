import Mathlib.LinearAlgebra.Trace
import Maggi
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section
namespace Maggi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Polar data of a locally finite vector measure. -/
structure Polar (μ : Measure E) (ν : E → E) : Prop where
  measurable : AEStronglyMeasurable ν μ
  unit : ∀ᵐ y ∂μ, ‖ν y‖ = 1

/-- Distributional definition with the representing measure and its polar supplied.
dx denotes Lebesgue measure. -/
structure Represents (dx : Measure E) (A F : Set E) (μ : Measure E) (ν : E → E)
    : Prop extends Polar μ ν where
  measurableSet : MeasurableSet F
  gaussGreen : ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X → tsupport X ⊆ A →
    (∫ x in F, LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap ∂dx) =
      ∫ x, ⟪X x, ν x⟫ ∂μ

def avg (μ : Measure E) (ν : E → E) (x : E) (r : ℝ) : E :=
  ⨍ y in closedBall x r, ν y ∂μ

def cost (μ : Measure E) (ν : E → E) (s : Set E) (w : E) : ℝ :=
  ∫ y in s, 1 - ⟪w, ν y⟫ ∂μ

namespace Polar
variable {μ : Measure E} {ν : E → E} (p : Polar μ ν)
include p

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrable {s : Set E} (hs : μ s ≠ ⊤) : IntegrableOn ν s μ := by
  have h : IntegrableOn (fun _ => (1:ℝ)) s μ := integrableOn_const.mpr (.inr (lt_top_iff_ne_top.mpr hs))
  exact Integrable.mono' h p.measurable.restrict
    ((ae_restrict_of_ae p.unit).mono fun _ h => h.le)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem nonneg {w : E} (hw : ‖w‖ = 1) (s : Set E) : 0 ≤ cost μ ν s w := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae p.unit] with y hy
  exact sub_nonneg.mpr ((real_inner_le_norm w (ν y)).trans (by rw [hw, hy, one_mul]))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem square {w : E} (hw : ‖w‖ = 1) (s : Set E) :
    cost μ ν s w = ∫ y in s, ‖ν y - w‖ ^ 2 / 2 ∂μ := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae p.unit] with y hy
  rw [norm_sub_sq_real, hw, hy, real_inner_comm]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem mono {w : E} (hw : ‖w‖ = 1) {s t : Set E} (ht : μ t ≠ ⊤) (h : s ⊆ t) :
    cost μ ν s w ≤ cost μ ν t w := by
  have hc : IntegrableOn (fun _ => (1:ℝ)) t μ := integrableOn_const.mpr (.inr (lt_top_iff_ne_top.mpr ht))
  apply setIntegral_mono_set (Integrable.sub hc (Integrable.const_inner w (p.integrable ht)))
  · filter_upwards [ae_restrict_of_ae p.unit] with y hy
    exact sub_nonneg.mpr ((real_inner_le_norm w (ν y)).trans (by rw [hw, hy, one_mul]))
  · exact Eventually.of_forall fun _ hy => h hy

variable [IsLocallyFiniteMeasure μ]

theorem localL1 : LocallyIntegrable ν μ := fun x =>
  ⟨closedBall x 1, closedBall_mem_nhds x one_pos, p.integrable (measure_closedBall_lt_top.ne)⟩

theorem concentrated : μ (reduced (avg μ ν))ᶜ = 0 := by
  suffices ∀ᵐ x ∂μ, x ∈ reduced (avg μ ν) from ae_iff.mp this
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average p.localL1, p.unit] with x hx hu
  exact ⟨ν x, by rwa [dist_zero_right], hx.comp (Besicovitch.tendsto_filterAt μ x)⟩

theorem ball_cost (x : E) (r : ℝ) (w : E) :
    cost μ ν (closedBall x r) w = μ.real (closedBall x r) * (1 - ⟪w, avg μ ν x r⟫) := by
  have hi := p.integrable (s := closedBall x r) measure_closedBall_lt_top.ne
  have hc : IntegrableOn (fun _ => (1:ℝ)) (closedBall x r) μ :=
    integrableOn_const.mpr (.inr measure_closedBall_lt_top)
  unfold cost avg
  rw [integral_sub hc (Integrable.const_inner w hi), integral_inner hi,
    ← measure_smul_setAverage ν measure_closedBall_lt_top.ne, real_inner_smul_right,
    setIntegral_const, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure μ] in
theorem avg_norm (x : E) (r : ℝ) : ‖avg μ ν x r‖ ≤ 1 := by
  unfold avg
  rw [setAverage_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h : ‖∫ y in closedBall x r, ν y ∂μ‖ ≤ μ.real (closedBall x r) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [integral_congr_ae (ae_restrict_of_ae p.unit), setIntegral_const, smul_eq_mul, mul_one]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  by_cases hz : μ.real (closedBall x r) = 0
  · simp [hz]
  · rw [inv_mul_cancel₀ hz]

theorem deviation {w : E} (hw : ‖w‖ = 1) (x : E) (r : ℝ) :
    μ.real (closedBall x r) * dist (avg μ ν x r) w ^ 2 ≤ 2 * cost μ ν (closedBall x r) w := by
  rw [p.ball_cost, dist_eq_norm, norm_sub_sq_real, hw, real_inner_comm, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  nlinarith [p.avg_norm x r, norm_nonneg (avg μ ν x r)]

end Polar
end Maggi
