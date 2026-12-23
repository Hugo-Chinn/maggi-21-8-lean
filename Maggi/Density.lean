import Maggi.Perimeter

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal symmDiff

noncomputable section
namespace Maggi

/- Reverse iteration. If the phase radius at R were too small, then it
would decay geometrically on radii decreasing to the positive radius R/2. -/
set_option maxHeartbeats 800000 in
theorem noncollapse {m : ℕ} {f : ℝ → ℝ} {R D : ℝ} (hm : 0 < m)
    (hR : 0 < R) (hD : 0 ≤ D) (pos : ∀ s, 0 < s → s ≤ R → 0 < f s)
    (mono : ∀ s t, 0 < s → s ≤ t → t ≤ R → f s ≤ f t)
    (step : ∀ s t, 0 < s → s < t → t ≤ R → f s ^ m * (t-s) ≤ D * f t ^ (m+1)) :
    R ≤ (4 * 2^m * D) * f R := by
  by_contra! h
  let q := (1/2:ℝ)
  let r := fun j : ℕ => R/2 + R/2*q^j
  have hq : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have lo (j : ℕ) : R/2 < r j := lt_add_of_pos_right _ (by positivity)
  have hi (j : ℕ) : r j ≤ R := by
    have := mul_le_of_le_one_right (show (0:ℝ) ≤ R/2 by positivity) (pow_le_one₀ hq.le hq1.le (n:=j))
    unfold r
    linarith
  have hp (j : ℕ) := pos (r j) (lt_trans (by positivity) (lo j)) (hi j)
  have hpR := pos R hR le_rfl
  have decay (j : ℕ) : f (r j) ≤ f R * q^j := by
    induction j with
    | zero => simpa only [pow_zero,mul_one] using mono (r 0) R (lt_trans (by positivity) (lo 0)) (hi 0) le_rfl
    | succ j ih =>
      have gap : r j - r (j+1) = R/4 * q^j := by
        unfold r
        rw [pow_succ]
        unfold q
        ring
      have hg : 0 < r j - r (j+1) := by rw [gap]; positivity
      apply (pow_le_pow_iff_left₀ (hp _).le (by positivity) hm.ne').mp
      apply le_of_mul_le_mul_right _ hg
      refine (step _ _ (lt_trans (by positivity) (lo (j+1))) (sub_pos.mp hg) (hi j)).trans ?_
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp j).le ih _) hD).trans ?_
      rw [gap, pow_succ q j]
      have hsmall : D * f R ≤ q^m * (R/4) := by
        unfold q
        rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        linarith
      calc
        _ = D * f R * ((f R * q^j)^m * q^j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = _ := by rw [← mul_assoc (f R) (q^j) q, mul_pow (f R * q^j) q]; ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul (f R)
  rw [mul_zero] at ht
  have hp' := pos (R/2) (by positivity) (by linarith)
  obtain ⟨j,hj⟩ := (ht.eventually_lt_const hp').exists
  exact (not_le.mpr hj) ((mono _ _ (by positivity) (lo j).le (hi j)).trans (decay j))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {dx μ : Measure E} {A F : Set E} {ν : E → E} {Λ r₀ : ℝ} {m : ℕ}

/-- Smaller phase volume and its n-th root, n=m+1. -/
def phase (dx : Measure E) (F : Set E) (x : E) (r : ℝ) :=
  min (dx.real (F ∩ ball x r)) (dx.real (Fᶜ ∩ ball x r))

def phaseRadius (m : ℕ) (dx : Measure E) (F : Set E) (x : E) (r : ℝ) :=
  phase dx F x r ^ ((↑(m+1) : ℝ)⁻¹)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem phase_pow (m : ℕ) (x : E) (r : ℝ) :
    phaseRadius m dx F x r ^ (m+1) = phase dx F x r := by
  have h : 0 ≤ phase dx F x r := le_min measureReal_nonneg measureReal_nonneg
  unfold phaseRadius
  rw [← Real.rpow_mul_natCast h, inv_mul_cancel₀ (by positivity), Real.rpow_one]

/-- Two geometric ingredients, stated independently of minimality.
The last field is the cost of cutting out or filling the smaller phase
at a suitable intermediate radius. -/
structure Cuts (dx : Measure E) (A F : Set E) (μ : Measure E) (m : ℕ) where
  I : ℝ
  J : ℝ
  hI : 0 ≤ I
  hJ : 0 ≤ J
  iso : ∀ x ∈ A ∩ frontier F, ∀ r : ℝ, 0 < r → closedBall x r ⊆ A →
    phaseRadius m dx F x r ^ m ≤ I * μ.real (closedBall x r)
  cut : ∀ x ∈ A ∩ frontier F, ∀ s t : ℝ, 0 < s → s < t → closedBall x t ⊆ A →
    ∃ (G : Set E) (σ : Measure E) (η : E → E), IsLocallyFiniteMeasure σ ∧
      Represents dx A G σ η ∧ closure (F ∆ G) ⊆ ball x t ∧
      dx.real (F ∆ G) ≤ phase dx F x t ∧
      σ.real (ball x t) + μ.real (closedBall x s) ≤
        μ.real (ball x t) + J * phase dx F x t / (t-s)

variable [IsLocallyFiniteMeasure dx]

theorem Minimizer.real_compare (h : Minimizer dx A F μ ν Λ r₀) {x : E} {r : ℝ}
    (hr : 0 < r) (hr₀ : r < r₀) (ha : closedBall x r ⊆ A)
    {G : Set E} {σ : Measure E} {η : E → E} [IsLocallyFiniteMeasure σ]
    (rep : Represents dx A G σ η) (inc : closure (F ∆ G) ⊆ ball x r) :
    μ.real (ball x r) ≤ σ.real (ball x r) + Λ * dx.real (F ∆ G) := by
  have hσ : σ (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hd : dx (F ∆ G) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (subset_closure.trans inc)) measure_ball_lt_top).ne
  have ht := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd (a := ENNReal.ofReal Λ)
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hσ,ht⟩)
    (h.compare x r hr hr₀ ha G σ η inferInstance rep inc)
  rwa [ENNReal.toReal_add hσ ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal h.hΛ] at hh

namespace Cuts
variable (c : Cuts dx A F μ m)

def L := (4 * 2^m * (c.I*(c.J+1)))^m * c.I

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure dx] in
theorem L_nonneg : 0 ≤ c.L := by
  have := c.hI
  have := c.hJ
  unfold L
  positivity

theorem mass_bound (h : Minimizer dx A F μ ν Λ r₀)
    {x : E} (hx : x ∈ A ∩ frontier F) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t < r₀) (ha : closedBall x t ⊆ A) :
    μ.real (closedBall x s) ≤ Λ * phase dx F x t + c.J * phase dx F x t / (t-s) := by
  obtain ⟨G,σ,η,hσ,rep,inc,hvol,hcut⟩ := c.cut x hx s t hs hst ha
  have cmp := h.real_compare (hs.trans hst) ht ha rep inc
  linarith only [cmp,hcut,mul_le_mul_of_nonneg_left hvol h.hΛ]

variable [IsLocallyFiniteMeasure μ]

/- A missing phase would force zero perimeter on the concentric half ball. -/
include c in
theorem phases (h : Minimizer dx A F μ ν Λ r₀)
    {x : E} (hx : x ∈ A ∩ frontier F) {t : ℝ} (ht : 0 < t)
    (ht₀ : t < r₀) (ha : closedBall x t ⊆ A) : 0 < phase dx F x t := by
  have hnn : 0 ≤ phase dx F x t := le_min measureReal_nonneg measureReal_nonneg
  by_contra! hn
  have hb := c.mass_bound h hx (half_pos ht) (half_lt_self ht) ht₀ ha
  rw [le_antisymm hn hnn] at hb
  have hμ : μ (closedBall x (t/2)) ≠ 0 := fun hz =>
    (h.normalized x hx.1).mp hx.2 _ (half_pos ht) (measure_mono_null ball_subset_closedBall hz)
  exact (not_le.mpr (ENNReal.toReal_pos hμ measure_closedBall_lt_top.ne)) (by simpa [measureReal_def] using hb)

set_option maxHeartbeats 800000 in
theorem phase_lower (h : Minimizer dx A F μ ν Λ r₀) (hm : 0 < m)
    {x : E} (hx : x ∈ A ∩ frontier F) {R : ℝ} (hR : 0 < R) (hR₀ : R < r₀)
    (ha : closedBall x R ⊆ A) :
    R ≤ 4 * 2^m * (c.I*(c.J+1)) * phaseRadius m dx F x R := by
  have hI := c.hI
  have hJ := c.hJ
  have incl (s : ℝ) (hs : s ≤ R) := (closedBall_subset_closedBall hs).trans ha
  refine noncollapse hm hR (by positivity) ?_ ?_ ?_
  · intro s hs hs'
    exact Real.rpow_pos_of_pos (c.phases h hx hs (hs'.trans_lt hR₀) (incl s hs')) _
  · intro s t _ hst _
    have hvol (G : Set E) : dx.real (G ∩ ball x s) ≤ dx.real (G ∩ ball x t) :=
      measureReal_mono (inter_subset_inter_right _ (ball_subset_ball hst))
        ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    exact Real.rpow_le_rpow (le_min measureReal_nonneg measureReal_nonneg)
      (min_le_min (hvol F) (hvol Fᶜ)) (by positivity)
  intro s t hs hst ht
  have hta := incl t ht
  have ht0 := hs.trans hst
  have hmass := c.mass_bound h hx hs hst (ht.trans_lt hR₀) hta
  have hgap := sub_pos.mpr hst
  have he : Λ * (t-s) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith : t-s ≤ r₀) h.hΛ).trans h.small
  have hph := (c.phases h hx ht0 (ht.trans_lt hR₀) hta).le
  rw [phase_pow, mul_assoc c.I]
  calc
    _ ≤ c.I * μ.real (closedBall x s) * (t-s) :=
      mul_le_mul_of_nonneg_right (c.iso x hx s hs (incl s (hst.le.trans ht))) hgap.le
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hI
      refine (mul_le_mul_of_nonneg_right hmass hgap.le).trans ?_
      rw [add_mul, div_mul_cancel₀ _ hgap.ne']
      nlinarith only [mul_le_mul_of_nonneg_right he hph]

set_option maxHeartbeats 800000 in
theorem lower (h : Minimizer dx A F μ ν Λ r₀) (hm : 0 < m)
    {x : E} (hx : x ∈ A ∩ frontier F) {R : ℝ} (hR : 0 < R) (hR₀ : R < r₀)
    (ha : closedBall x R ⊆ A) :
    R^m ≤ c.L * μ.real (closedBall x R) := by
  have hI := c.hI
  have hJ := c.hJ
  have hn := c.phase_lower h hm hx hR hR₀ ha
  unfold L
  rw [mul_assoc _ c.I]
  have hp := pow_le_pow_left₀ hR.le hn m
  rw [mul_pow] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (c.iso x hx R hR ha) (by positivity))

end Cuts
end Maggi
