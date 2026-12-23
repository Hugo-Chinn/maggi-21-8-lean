import Maggi.Slab

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The one-step assertion makes no angle assumption. -/
structure Step (F S : Set E) (Λ γ : ℝ) where
  a : ℝ
  δ : ℝ
  ε : ℝ
  r₀ : ℝ
  ha : 0 < a
  ha1 : a < 1
  hd : 0 < δ
  he : 0 < ε
  hr : 0 < r₀
  tilt : ∀ x ∈ S, ∀ r e : ℝ, 0 < r → r ≤ r₀ → 0 < e → e ≤ ε → Λ*r ≤ δ*e →
    ∀ v, Slab F x r e v → ∃ w, Slab F x (r*a) (e*a^γ) w

variable {F S : Set E} {Λ γ R e a q L : ℝ} {x y v w u : E}

theorem Slab.restrict (h : Slab F x R e v) {r d : ℝ} (hr : r ≤ R) (hd : e*R ≤ d*r) :
    Slab F x r d v := by
  have inc : closedBall x r ⊆ closedBall x R := closedBall_subset_closedBall hr
  exact ⟨h.unit,fun _ hy hf => (h.inside _ (inc hy) hf).trans hd,
    fun _ hy hf => (neg_le_neg hd).trans (h.outside _ (inc hy) hf)⟩

/-- Slabs approximating one limiting outward direction at all geometric scales. -/
def Track (F : Set E) (x v : E) (R e a q L : ℝ) : Prop :=
  ‖v‖ = 1 ∧ ∀ j : ℕ, ∃ w, Slab F x (R*a^j) (e*q^j) w ∧ dist w v ≤ L*q^j

def turn (a : ℝ) := 4*(1/a+1)

set_option maxHeartbeats 600000 in
theorem Step.track [CompleteSpace E] (s : Step F S Λ γ) (hg : 0 < γ) (hg1 : γ < 1/2)
    (hx : x ∈ S) (hR : 0 < R) (hr : R ≤ s.r₀) (he : 0 < e)
    (he' : e ≤ s.ε) (hf : Λ*R ≤ s.δ*e) (h : Slab F x R e v) :
    ∃ N, dist v N ≤ turn s.a*e/(1-s.a^γ) ∧
      Track F x N R e s.a (s.a^γ) (turn s.a*e/(1-s.a^γ)) := by
  classical
  let q := s.a^γ
  have ha := s.ha
  have hq : 0 < q := Real.rpow_pos_of_pos ha _
  have hq1 : q < 1 := Real.rpow_lt_one ha.le s.ha1 hg
  have haq : s.a ≤ q := (forcing_rate ha s.ha1 hg1).trans
    (by change q^2 ≤ q; nlinarith)
  let good := fun (j : ℕ) (w : E) => Slab F x (R*s.a^j) (e*q^j) w
  have next : ∀ j w, ∃ z, good j w → good (j+1) z := by
    intro j w
    by_cases hw : good j w
    · have hforcing : Λ*(R*s.a^j) ≤ s.δ*(e*q^j) := by
        rw [← mul_assoc,← mul_assoc]
        exact mul_le_mul hf (pow_le_pow_left₀ ha.le haq _) (by positivity)
          (mul_nonneg s.hd.le he.le)
      obtain ⟨z,hz⟩ := s.tilt x hx _ _ (by positivity)
        ((mul_le_of_le_one_right hR.le (pow_le_one₀ ha.le s.ha1.le)).trans hr)
        (by positivity) ((mul_le_of_le_one_right he.le (pow_le_one₀ hq.le hq1.le)).trans he')
        hforcing w hw
      exact ⟨z,fun _ => by simpa [good,q,pow_succ,mul_assoc] using hz⟩
    · exact ⟨w,fun hh => (hw hh).elim⟩
  choose step hstep using next
  let W : ℕ → E := Nat.rec v step
  have all (j : ℕ) : good j (W j) := by
    induction j with
    | zero => simpa [W,good] using h
    | succ j ih => exact hstep j (W j) ih
  have changeDir (j : ℕ) : dist (W j) (W (j+1)) ≤ turn s.a*e*q^j := by
    have hj : Slab F x (R*s.a^(j+1)) (e*q^j/s.a) (W j) := by
      apply Slab.restrict (all j)
      · rw [pow_succ,← mul_assoc]; exact mul_le_of_le_one_right (by positivity) s.ha1.le
      · rw [pow_succ]; apply le_of_eq; field_simp; ring
    have hp : 0 < R*s.a^(j+1) := by positivity
    refine (hj.compare (all (j+1)) hp (by positivity) (by positivity)
      (by simpa using (half_pos hp).le)).trans ?_
    have hle := mul_le_of_le_one_right (show 0 ≤ e*q^j by positivity) hq1.le
    rw [pow_succ]
    unfold turn
    simp only [div_eq_mul_inv]
    linarith only [hle]
  obtain ⟨N,hN,tail⟩ := limit_bound hq1 changeDir
  refine ⟨N,by simpa [W] using tail 0,?_,?_⟩
  · have hu : Tendsto (fun j => ‖W j‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun j => (Slab.unit (all j)).symm)
    exact tendsto_nhds_unique hN.norm hu
  intro j
  exact ⟨W j,all j,(tail j).trans (le_of_eq (by unfold q; ring))⟩

theorem Track.same (h : Track F x v R e a q L) (k : Track F y w R e a q L)
    (hr : 0 < R) (ha : 0 < a) (he : 0 ≤ e) (hq : 0 < q)
    (j : ℕ) (hd : dist x y ≤ R*a^j/2) :
    dist v w ≤ (2*L+8*e)*q^j := by
  obtain ⟨u,hu,hu'⟩ := h.2 j
  obtain ⟨t,ht,ht'⟩ := k.2 j
  have hh := hu.compare ht (by positivity) (by positivity) (by positivity) hd
  linarith [dist_triangle v u w,dist_triangle u t w,dist_comm u v]

theorem Track.tangent (h : Track F x v R e a q L)
    (hr : 0 < R) (ha : 0 < a) (ha1 : a < 1) (hq : 0 < q) (hq1 : q < 1) (he : 0 ≤ e)
    {u : E} (flat : ∀ d : ℝ, 0 < d → ∀ᶠ r : ℝ in 𝓝[>] 0, Slab F x r d u) :
    v = u := by
  have rt : Tendsto (fun j : ℕ => R*a^j) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => mem_Ioi.mpr (by positivity)⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).const_mul R
  by_contra hn
  have hd := dist_pos.mpr hn
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul (L+4*e)
  rw [mul_zero] at ht
  obtain ⟨j,hj,hj'⟩ := ((rt.eventually (flat _ (show 0 < dist v u/8 by positivity))).and
    (ht.eventually_lt_const (half_pos hd))).exists
  obtain ⟨z,hz,hz'⟩ := h.2 j
  have hp : 0 < R*a^j := by positivity
  have hh := hz.compare hj hp (by positivity) (by positivity) (by simpa using (half_pos hp).le)
  linarith [dist_triangle_left v u z]

def K (a e L : ℝ) := 2*L+8*e+2*e/a

set_option maxHeartbeats 600000 in
theorem Track.pair (h : Track F x v R e a (a^γ) L) (k : Track F y w R e a (a^γ) L)
    (hy : y ∈ frontier F) (hr : 0 < R) (ha : 0 < a) (ha1 : a < 1)
    (he : 0 ≤ e) (hL : 0 ≤ L) (hg : 0 < γ) (hd : dist x y ≤ R/2) (hne : x ≠ y) :
    ∃ b : ℝ, b ≤ K a e L ∧ b ≤ (K a e L * (2/R)^γ / a^γ) * dist x y ^ γ ∧
      dist v w ≤ b ∧ |⟪v,y-x⟫| ≤ b * dist x y := by
  have hp := dist_pos.mpr hne
  have hq := Real.rpow_pos_of_pos ha γ
  have hq1 := Real.rpow_lt_one ha.le ha1 hg
  obtain ⟨j,hlo,hup,hj⟩ := scale ha ha1 hg
    (by positivity : 0 < 2*dist x y / R) ((div_le_one hr).mpr (by linarith))
  have hK : 0 ≤ K a e L := by unfold K; positivity
  refine ⟨K a e L*(a^γ)^j,mul_le_of_le_one_right hK (pow_le_one₀ hq.le hq1.le),?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left hj hK).trans ?_
    rw [show 2*dist x y / R = 2/R*dist x y by ring, Real.mul_rpow (by positivity) hp.le]
    exact le_of_eq (by ring)
  · have hdd : dist x y ≤ R*a^j/2 := by linarith [(div_le_iff₀' hr).mp hup]
    exact (h.same k hr ha he hq j hdd).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · obtain ⟨z,hz,hz'⟩ := h.2 j
    have hb := (div_le_iff₀' hr).mp hup
    have hl := (lt_div_iff₀' hr).mp hlo
    rw [pow_succ] at hl
    have hc := hz.edge hy (by linarith [dist_comm y x])
    have hd' := abs_real_inner_le_norm (z-v) (y-x)
    rw [inner_sub_left, ← dist_eq_norm, ← dist_eq_norm, dist_comm y x] at hd'
    have h₀ : |⟪v,y-x⟫| ≤ |⟪z,y-x⟫| + |⟪z,y-x⟫ - ⟪v,y-x⟫| := by
      simpa using abs_sub ⟪z,y-x⟫ (⟪z,y-x⟫ - ⟪v,y-x⟫)
    have h₁ : R*a^j ≤ 2*dist x y/a := (le_div_iff₀ ha).mpr (by linarith)
    refine h₀.trans ((add_le_add (hc.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
      (hd'.trans (mul_le_mul_of_nonneg_right hz' hp.le))).trans ?_)
    calc
      _ = (L+2*e/a)*(a^γ)^j*dist x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold K; linarith) (by positivity)) hp.le

end Maggi.Water
