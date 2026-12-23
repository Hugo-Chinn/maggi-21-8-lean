import Maggi.TestField

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsLocallyFiniteMeasure μ]
  {ν : E → E} {m : ℕ} {A F : Set E} {x z : E} {r α M Λ : ℝ}

/-- The usual local weak first variation inequality, restricted to one ball. -/
def Variation (μ : Measure E) (ν : E → E) (x : E) (r Λ : ℝ) : Prop :=
  ∀ X : E → E, ContDiff ℝ 1 X → tsupport X ⊆ ball x r →
    IntegrableOn (fun y => divP (ν y) (fderiv ℝ X y)) (closedBall x r) μ ∧
    (∫ y in closedBall x r, divP (ν y) (fderiv ℝ X y) ∂μ) ≤
      Λ * ∫ y in closedBall x r, ‖X y‖ ∂μ

def test (x z : E) (r t c : ℝ) (b y : E) := r • probe t c b (shift x r z y)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem test_deriv (hr : 0 < r) (b y : E) (t c : ℝ) :
    fderiv ℝ (test x z r t c b) y = fderiv ℝ (probe t c b) (shift x r z y) := by
  have hd : HasFDerivAt (shift x r z) (r⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    (((hasFDerivAt_id (𝕜:=ℝ) y).sub_const x).const_smul r⁻¹).sub_const _
  have hy := (((probe_c1 t c b).differentiable le_rfl (shift x r z y)).hasFDerivAt.comp y hd)
  have hh := (hy.const_smul r).fderiv
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,smul_smul,
    mul_inv_cancel₀ hr.ne',one_smul] at hh
  exact hh

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem test_vanish (hr : 0 < r) {t : ℝ} (ht : 0 < t) (c : ℝ) (b : E)
    (y : E) (hy : y ∉ closedBall z (r*(t/2))) : test x z r t c b y = 0 := by
  have hh : t/2 ≤ ‖shift x r z y‖ := by
    rw [shift,pos,pos,← smul_sub,show y-x-(z-x) = y-z by abel,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),← dist_eq_norm,le_inv_mul_iff₀ hr]
    exact (not_le.mp (mt mem_closedBall.mpr hy)).le
  rw [test,probe_zero c b ht.le hh,smul_zero]

/-- A radial density normalization is used only as the initial value for
the monotonicity argument. -/
def Seed (μ : Measure E) (m : ℕ) (x : E) (r α : ℝ) :=
  ∀ᵐ z ∂μ, dist z x < r/2 → ∀ f : E → ℝ, Continuous f →
    Tendsto (fun t => α * raw μ (closedBall x r) (shift x r z) f t / t^(m+4))
      (𝓝[>] (0:ℝ)) (𝓝 (f z))

set_option maxHeartbeats 1200000 in
theorem balance_of_variation (dim : Module.finrank ℝ E = m+1)
    (p : Polar μ ν) (hr : 0 < r) (hΛ : 0 ≤ Λ) (hα : 0 < α)
    (seed : Seed μ m x r α) (var : Variation μ ν x r Λ)
    (growth : ∀ᵐ z ∂μ, dist z x < r/2 → ∀ t : ℝ, 0 < t → t < 1 →
      α*μ.real (closedBall z (r*(t/2))) ≤ M*t^m) :
    Balance μ ν m x r α Λ M := by
  refine ⟨hα,seed,?_⟩
  filter_upwards [growth] with z hz
  intro hd f b hf hn t ht ht'
  let c := 1 + ⟪b,pos x r z⟫
  let X := test x z r t c b
  let D := closedBall x r
  let B := closedBall z (r*(t/2))
  have eq (y : E) : c+⟪b,shift x r z y⟫ = f y := by
    rw [hf,shift,inner_sub_right]; unfold c; ring
  have hsub : B ⊆ ball x r := by
    intro y hy
    apply mem_ball.mpr
    nlinarith [dist_triangle y z x,mem_closedBall.mp hy]
  have hs : tsupport X ⊆ ball x r := by
    refine subset_trans (closure_minimal ?_ isClosed_closedBall) hsub
    intro y hy
    by_contra h
    exact hy (test_vanish hr ht c b y h)
  have hc : ContDiff ℝ 1 X :=
    contDiff_const.smul ((probe_c1 t c b).comp ((contDiff_const.smul (contDiff_id.sub contDiff_const)).sub contDiff_const))
  obtain ⟨hint,hineq⟩ := var X hc hs
  have same : (fun y => divP (ν y) (fderiv ℝ X y)) =ᵐ[μ.restrict D]
      projected m f ν (shift x r z) t := by
    filter_upwards [ae_restrict_of_ae p.unit] with y hy
    dsimp [X]
    rw [test_deriv hr,probe_div dim _ hy,eq]
    rfl
  refine ⟨Integrable.congr hint same,?_⟩
  have hn' : ∀ᵐ y ∂μ.restrict B, f y ∈ Icc (0:ℝ) 2 :=
    ae_mono (Measure.restrict_mono (hsub.trans ball_subset_closedBall) le_rfl) hn
  have est : (∫ y in D, ‖X y‖ ∂μ) ≤ r*((1+‖b‖)*t^5)*μ.real B := by
    have eq' : (∫ y in B, ‖X y‖ ∂μ.restrict D) = ∫ y in D, ‖X y‖ ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        by rw [show X y = 0 from test_vanish hr ht c b y hy,norm_zero]
    rw [Measure.restrict_restrict measurableSet_closedBall,
      inter_eq_self_of_subset_left (hsub.trans ball_subset_closedBall)] at eq'
    rw [← eq']
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const_ae (s := B) measure_closedBall_lt_top ?_
    filter_upwards [hn'] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    unfold X test
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [← eq] at hy
    exact mul_le_mul_of_nonneg_left (probe_le ht ht' hy) hr.le
  rw [← integral_congr_ae same]
  refine (mul_le_mul_of_nonneg_left (hineq.trans (mul_le_mul_of_nonneg_left est hΛ)) hα.le).trans ?_
  have final := mul_le_mul_of_nonneg_left (hz hd t ht ht')
    (show 0 ≤ Λ*r*(1+‖b‖)*t^5 by positivity)
  change α*(Λ*(r*((1+‖b‖)*t^5)*μ.real B)) ≤ _
  change _ * (α*μ.real B) ≤ _ at final
  rw [show m+4+1 = m+5 by omega,pow_add]
  linarith only [final]

end Maggi.Water
