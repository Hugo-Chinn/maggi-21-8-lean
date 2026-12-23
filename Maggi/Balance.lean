import Maggi.Radial
import Maggi.Identify

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable [MeasurableSpace E] {μ : Measure E} {x z : E} {r α M Λ : ℝ} {m : ℕ}
  {ν : E → E} {A F : Set E} {dx : Measure E} {r₀ : ℝ}

def shift (x : E) (r : ℝ) (z y : E) := pos x r y - pos x r z

/-- The divergence term for a rank m projection, in dimensionless coordinates.
The omitted normal component enters the identity with a positive sign. -/
def projected (m : ℕ) (f : E → ℝ) (ν u : E → E) (t : ℝ) (y : E) :=
  f y * ((m:ℝ)*cutoff t (u y)^2 -
    4*cutoff t (u y)*(‖u y‖^2-⟪ν y,u y⟫^2))

/-- Analytic data on one fixed ball. The seed is only required almost everywhere.
The second field is the expanded radial first variation with its growth error. -/
structure Balance (μ : Measure E) (ν : E → E) (m : ℕ) (x : E)
    (r α Λ M : ℝ) : Prop where
  posα : 0 < α
  seed : ∀ᵐ z ∂μ, dist z x < r/2 → ∀ f : E → ℝ, Continuous f →
    Tendsto (fun t => α * raw μ (closedBall x r) (shift x r z) f t / t^(m+4))
      (𝓝[>] (0:ℝ)) (𝓝 (f z))
  variation : ∀ᵐ z ∂μ, dist z x < r/2 →
    ∀ (f : E → ℝ) (b : E), (∀ y, f y = 1 + ⟪b,pos x r y⟫) →
    (∀ᵐ y ∂μ.restrict (closedBall x r), f y ∈ Icc (0:ℝ) 2) →
    ∀ t : ℝ, 0 < t → t < 1 →
      IntegrableOn (projected m f ν (shift x r z) t) (closedBall x r) μ ∧
      α * (∫ y in closedBall x r, projected m f ν (shift x r z) t y ∂μ) ≤
        (M * Λ * r * (1+‖b‖)) * t^(m+4+1)

private theorem discard (n : ℕ) (s w t b : ℝ) (hs : 0 ≤ s) :
    ((n:ℝ)+4)*(s*(max (t^2/4-w^2) 0)^2) - t*(s*(t*max (t^2/4-w^2) 0)) ≤
    s*((n:ℝ)*max (t^2/4-w^2) 0 ^ 2 - 4*max (t^2/4-w^2) 0*(w^2-b^2)) := by
  rcases le_total (t^2/4-w^2) 0 with h | h
  · simp [max_eq_right h]
  rw [max_eq_left h]
  linarith only [mul_nonneg (mul_nonneg hs h) (sq_nonneg b)]

variable [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure μ]

set_option maxHeartbeats 700000 in
theorem balance_bound {D : Set E} {f : E → ℝ} {u : E → E} {t : ℝ}
    (hc : IsCompact D) (hf : Continuous f) (hu : Continuous u)
    (hn : ∀ᵐ y ∂μ.restrict D, f y ∈ Icc (0:ℝ) 2)
    (hi : IntegrableOn (projected m f ν u t) D μ) :
    ((↑(m+4) : ℝ)*raw μ D u f t - t*rate μ D u f t) ≤
    ∫ y in D, projected m f ν u t y ∂μ := by
  have h₁ : IntegrableOn (fun y => (↑(m+4):ℝ)*(f y*cutoff t (u y)^2)) D μ :=
    ContinuousOn.integrableOn_compact hc (by unfold cutoff; fun_prop)
  have h₂ : IntegrableOn (fun y => t*(f y*(t*cutoff t (u y)))) D μ :=
    ContinuousOn.integrableOn_compact hc (by unfold cutoff; fun_prop)
  rw [raw,rate,← integral_const_mul,← integral_const_mul,← integral_sub h₁ h₂]
  apply integral_mono_ae (Integrable.sub h₁ h₂) hi
  filter_upwards [hn] with y hy
  simp only [Pi.sub_apply,projected,cutoff,Nat.cast_add,Nat.cast_ofNat]
  exact discard m _ _ _ _ hy.1

/-- Passing from almost every center to a point in the perimeter support
uses continuity of the smoothed quantity, not continuity of the normal. -/
theorem Balance.mean (bal : Balance μ ν m x r α Λ M)
    (hs : ∀ s : ℝ, 0 < s → μ (ball z s) ≠ 0)
    (hz : dist z x < r/2)
    {f : E → ℝ} {b : E} (hf : Continuous f) (he : ∀ y, f y = 1 + ⟪b,pos x r y⟫)
    (hn : ∀ᵐ y ∂μ.restrict (closedBall x r), f y ∈ Icc (0:ℝ) 2) :
    f z ≤ α*(∫ y in closedBall x r, f y * weight (pos x r z) (pos x r y) ∂μ) +
      M*Λ*r*(1+‖b‖) := by
  let J := fun p : E => ∫ y in closedBall x r, f y * weight (pos x r p) (pos x r y) ∂μ
  have hj : Continuous J := continuous_parametric_integral_of_continuous
    (f := fun p y => f y * weight (pos x r p) (pos x r y))
    (by unfold Function.uncurry weight pos; fun_prop) (isCompact_closedBall _ _)
  have key : ∀ᵐ p ∂μ, dist p x < r/2 → f p ≤ α*J p + M*Λ*r*(1+‖b‖) := by
    filter_upwards [bal.seed,bal.variation] with p hseed hv
    intro hp
    have hu : Continuous (shift x r p) := by unfold shift pos; fun_prop
    have h := mean_of_rate (err := M*Λ*r*(1+‖b‖)) (isCompact_closedBall _ _)
      hu hf (hseed hp f hf) (fun t ht ht' => by
        obtain ⟨hi,hb⟩ := hv hp f b he hn t ht ht'
        exact (mul_le_mul_of_nonneg_left (balance_bound (isCompact_closedBall _ _)
          hf hu hn hi) bal.posα.le).trans hb)
    simpa [J,weight,raw,shift,cutoff] using h
  by_contra! hbad
  have bad : ∀ᶠ p in 𝓝 z, dist p x < r/2 ∧ α*J p + M*Λ*r*(1+‖b‖) < f p :=
    ((continuous_id.dist continuous_const).continuousAt.eventually (gt_mem_nhds hz)).and
      (isOpen_lt (by fun_prop : Continuous (fun p => α*J p + M*Λ*r*(1+‖b‖))) hf |>.mem_nhds hbad)
  obtain ⟨s,hsp,hsb⟩ := Metric.mem_nhds_iff.mp bad
  apply hs s hsp
  refine measure_mono_null ?_ (ae_iff.mp key)
  intro p hp hh
  exact (not_le.mpr (hsb hp).2) (hh (hsb hp).1)

theorem Balance.lower (bal : Balance μ ν m x r α Λ M)
    (hs : ∀ s : ℝ, 0 < s → μ (ball x s) ≠ 0) (hr : 0 < r) :
    1 ≤ α*μ.real (closedBall x r) + M*Λ*r := by
  have h := bal.mean hs (by rw [dist_self]; positivity)
    (f := fun _ => (1:ℝ)) (b := 0) continuous_const (by simp)
    (Eventually.of_forall fun _ => ⟨zero_le_one,by norm_num⟩)
  simp only [norm_zero,add_zero,mul_one,one_mul] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ bal.posα.le) le_rfl)
  have h₁ := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := closedBall x r)
    (f := fun y => weight (pos x r x) (pos x r y)) (C := 1)
    measure_closedBall_lt_top (fun y _ => by
      unfold weight
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (le_max_right _ _) (max_le (by nlinarith [sq_nonneg ‖pos x r y - pos x r x‖]) zero_le_one))
  rw [one_mul,Real.norm_eq_abs] at h₁
  exact (le_abs_self _).trans h₁

end Maggi.Water
