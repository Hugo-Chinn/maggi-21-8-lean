import Maggi.Excess

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

noncomputable section
namespace Maggi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- The non-elementary improvement estimate, only in the excess-dominated case.
K * a^m * (a^γ)^2 is the coefficient of the linear radius error. -/
structure Decay (μ : Measure E) (ν : E → E) (m : ℕ) (γ : ℝ) (S : Set E) where
  a : ℝ
  K : ℝ
  C : ℝ
  ε : ℝ
  r₀ : ℝ
  ha : 0 < a
  ha1 : a < 1
  hK : 0 ≤ K
  hC : 0 ≤ C
  hε : 0 < ε
  hr : 0 < r₀
  chooseScale : 2*C*a ≤ (a^γ)^2
  improve : ∀ x ∈ S, ∀ s : ℝ, 0 < s → s ≤ r₀ → ∀ w : E, ‖w‖ = 1 →
    excess μ ν m x s w ≤ ε →
    K*s*(a^m * (a^γ)^2) ≤ excess μ ν m x s w →
    ∃ v : E, ‖v‖ = 1 ∧ excess μ ν m x (s*a) v ≤
      C*(a^2 * excess μ ν m x s w + a*(K*s*(a^m*(a^γ)^2)))

namespace Decay
variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
  {ν : E → E} {m : ℕ} {γ L R : ℝ} {S : Set E} (d : Decay μ ν m γ S)

def extExcess (R : ℝ) (x : E) (j : ℕ) (w : E) : ℝ :=
  if ‖w‖ = 1 then excess μ ν m x (R*d.a^j) w else d.ε+1

def A (L : ℝ) := 4 * (2*L / d.a^m)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsLocallyFiniteMeasure μ] in
theorem unit {x w : E} {j : ℕ}
    (h : energy d.a (d.K*R) j (d.extExcess R x j w) ≤ d.ε) : ‖w‖ = 1 := by
  by_contra hw
  have he := (max_le_iff.mp h).1
  rw [extExcess, if_neg hw] at he
  linarith

set_option maxHeartbeats 800000 in
theorem tilt (p : Polar μ ν) (hg : 0 < γ) (hL : 0 ≤ L) (hR : 0 < R)
    (hR0 : R ≤ d.r₀) {x : E} (hx : x ∈ S)
    (lower : ∀ t : ℝ, 0 < t → t ≤ R → t^m ≤ L * μ.real (closedBall x t))
    (j : ℕ) (w : E) (h : energy d.a (d.K*R) j (d.extExcess R x j w) ≤ d.ε) :
    ∃ v, d.extExcess R x (j+1) v ≤ (d.a^γ)^2 * energy d.a (d.K*R) j (d.extExcess R x j w) ∧
      dist w v ≤ √(d.A L) * √(energy d.a (d.K*R) j (d.extExcess R x j w)) := by
  have hw := d.unit h
  rw [extExcess, if_pos hw] at h ⊢
  let s := R*d.a^j
  let Q := energy d.a (d.K*R) j (excess μ ν m x s w)
  let V := {v : E // ‖v‖ = 1}
  let v₀ : V := ⟨w,hw⟩
  let f : V → ℝ := fun v => excess μ ν m x (s*d.a) v.val
  have ha := d.ha
  have hs : 0 < s := mul_pos hR (pow_pos ha _)
  have hsR : s ≤ R := mul_le_of_le_one_right hR.le (pow_le_one₀ ha.le d.ha1.le)
  have ht := mul_pos hs ha
  have hts : s*d.a ≤ s := mul_le_of_le_one_right hs.le d.ha1.le
  have hlow := lower _ ht (hts.trans hsR)
  have hD := mul_nonneg d.hK hR.le
  have hQ : 0 ≤ Q := (mul_nonneg hD (pow_nonneg ha.le _)).trans (le_max_right _ _)
  have hA : 0 ≤ d.A L := by unfold A; positivity
  have split : ∃ v : V, f v ≤ (d.a^γ)^2 * Q ∧
      dist v₀ v ≤ √(d.A L) * √Q := by
    refine tilt_of_two_cases (m := m) ha d.ha1 d.hC hA hD d.chooseScale
      (p.shrink hw hs ha d.ha1) ?_ ?_
    · intro hdom
      have heq : d.K * R * d.a^j = d.K * s := mul_assoc _ _ _
      rw [heq] at hdom ⊢
      obtain ⟨v,hv,hv'⟩ := d.improve x hx s hs (hsR.trans hR0) w hw (max_le_iff.mp h).1 hdom
      exact ⟨⟨v,hv⟩,hv'⟩
    · intro v hv
      have hq := Real.rpow_lt_one ha.le d.ha1 hg
      have hq0 := Real.rpow_pos_of_pos ha γ
      have hvQ : f v ≤ Q := hv.trans (mul_le_of_le_one_left hQ (pow_le_one₀ hq0.le hq.le))
      have hd : dist x x ≤ s*d.a := by simpa using ht.le
      have h1 := p.compare hw ha hL hs le_rfl hts hd hlow
        (show excess μ ν m x s w ≤ Q from le_max_left _ _)
      have h2 := p.compare v.property ha hL ht (mul_le_of_le_one_right ht.le d.ha1.le)
        le_rfl hd hlow hvQ
      change dist w v.val ^ 2 ≤ 4*(2*L/d.a^m) * Q
      have tr := dist_triangle_left w v.val (avg μ ν x (s*d.a))
      have ht2 := pow_le_pow_left₀ dist_nonneg tr 2
      nlinarith only [ht2,h1,h2,sq_nonneg
        (dist (avg μ ν x (s*d.a)) w - dist (avg μ ν x (s*d.a)) v.val)]
  obtain ⟨v,hv,hv'⟩ := split
  refine ⟨v.val, ?_, hv'⟩
  rw [extExcess, if_pos v.property, pow_succ, ← mul_assoc R]
  exact hv

set_option maxHeartbeats 800000 in
def patch (p : Polar μ ν) (hg : 0 < γ) (hg1 : γ < 1/2) (hL : 0 ≤ L)
    (hR : 0 < R) (hR0 : R ≤ d.r₀) (hK : d.K*R ≤ d.ε)
    {u : E} (hu : ‖u‖ = 1) {T : Set E} (hT : T ⊆ S)
    (start : ∀ x ∈ T, excess μ ν m x R u ≤ d.ε)
    (lower : ∀ z ∈ T, ∀ t : ℝ, 0 < t → t ≤ R → t^m ≤ L * μ.real (closedBall z t)) :
    Patch (avg μ ν) T γ R where
  hR := hR
  a := d.a
  D := d.K*R
  b := √d.ε
  ε := d.ε
  C := √(d.A L)
  u := u
  e := d.extExcess R
  ha := d.ha
  ha1 := d.ha1
  hg := hg
  hg1 := hg1
  hD := mul_nonneg d.hK hR.le
  hb := Real.sqrt_nonneg _
  hC := Real.sqrt_nonneg _
  small := (Real.sq_sqrt d.hε.le).le
  start := by
    intro x hx
    simpa only [energy, extExcess, if_pos hu, pow_zero, mul_one, Real.sq_sqrt d.hε.le] using
      (max_le (start x hx) hK)
  unit := by
    intro x _ j w h
    exact (dist_zero_right w).trans (d.unit h)
  tilt := fun x hx => d.tilt p hg hL hR hR0 (hT hx) (lower x hx)
  compare := by
    intro x _ z hz j w t h hlo ht hd
    have hw := d.unit h
    rw [extExcess, if_pos hw] at h ⊢
    rw [pow_succ, ← mul_assoc R] at hlo
    have ha := d.ha
    have hs : 0 < R*d.a^j := by positivity
    have htr := ht.trans (mul_le_of_le_one_right hR.le (pow_le_one₀ ha.le d.ha1.le))
    have hlow := lower z hz t ((mul_pos hs ha).trans hlo) htr
    have hQ := mul_nonneg (mul_nonneg d.hK hR.le) (pow_nonneg ha.le j)
    have hA : 0 ≤ 2*L/d.a^m := by positivity
    have hA' : 0 ≤ d.A L := mul_nonneg (by norm_num) hA
    rw [← Real.sqrt_mul hA']
    apply Real.le_sqrt_of_sq_le
    exact (p.compare hw ha hL hs hlo.le ht hd hlow (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA (by norm_num))
        (hQ.trans (le_max_right _ _)))

end Decay
end Maggi
