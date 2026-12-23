import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Set Metric
open scoped Topology

noncomputable section
namespace Maggi

/-- At scale j the radius has been normalized to 2 a^j. D absorbs the
initial radius and the coefficient of the volume error in (26.37). -/
def energy (a D : ℝ) (j : ℕ) (e : ℝ) := max e (D * a^j)

/-- The volume error decays at least as fast as a^(2γ). -/
theorem forcing_rate {a γ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : γ < 1/2) :
    a ≤ (a ^ γ)^2 := by
  calc
    a = a ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ a ^ (γ * (2 : ℕ)) :=
      Real.rpow_le_rpow_of_exponent_ge ha ha1.le (by norm_num; linarith)
    _ = _ := Real.rpow_mul_natCast ha.le γ 2

/-- Upgrade the tilted excess estimate to contraction of the maximum. -/
theorem energy_step {a D γ e f : ℝ} {j : ℕ} (ha : 0 < a) (ha1 : a < 1)
    (hg : γ < 1/2) (hD : 0 ≤ D)
    (hf : f ≤ (a ^ γ)^2 * energy a D j e) :
    energy a D (j+1) f ≤ (a ^ γ)^2 * energy a D j e := by
  refine max_le hf ?_
  calc
    D * a^(j+1) = a * (D * a^j) := by ring
    _ ≤ (a ^ γ)^2 * (D * a^j) :=
      mul_le_mul_of_nonneg_right (forcing_rate ha ha1 hg) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)

variable {V : Type*} [MetricSpace V]


/-- Scalar estimate following the case split on p. 352. Here F is the unweighted
volume error Λs, m=n-1 and q=a^γ. The two upper bounds come respectively
from cylinder inclusion and improvement by tilting (25.6). The last input
is the squared tilt estimate from comparison on the common smaller ball. -/
theorem tilt_of_two_cases {a q D e C A : ℝ} {j m : ℕ} {v : V} {nextE : V → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (chooseScale : 2*C*a ≤ q^2)
    (inclusion : a^m * nextE v ≤ e)
    (improve : D * a^j * (a^m * q^2) ≤ e →
      ∃ w, nextE w ≤ C * (a^2 * e + a * (D * a^j * (a^m * q^2))))
    (common : ∀ w, nextE w ≤ q^2 * energy a D j e →
      dist v w ^ 2 ≤ A * energy a D j e) :
    ∃ w, nextE w ≤ q^2 * energy a D j e ∧
      dist v w ≤ √A * √(energy a D j e) := by
  have hQ : 0 ≤ energy a D j e :=
    le_trans (mul_nonneg hD (pow_nonneg ha.le _)) (le_max_right _ _)
  have hE : e ≤ energy a D j e := le_max_left _ _
  have hF : D * a^j ≤ energy a D j e := le_max_right _ _
  have one : ∃ w, nextE w ≤ q^2 * energy a D j e := by
    rcases le_total e (D * a^j * (a^m * q^2)) with h | h
    · refine ⟨v, le_of_mul_le_mul_left ?_ (pow_pos ha m)⟩
      calc
        _ ≤ _ := inclusion
        _ ≤ _ := h
        _ ≤ energy a D j e * (a^m * q^2) :=
          mul_le_mul_of_nonneg_right hF (by positivity)
        _ = _ := by ring
    · obtain ⟨w, hw⟩ := improve h
      refine ⟨w, hw.trans ?_⟩
      have hfirst : a^2 * e ≤ a * energy a D j e :=
        (mul_le_mul_of_nonneg_left hE (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (by nlinarith) hQ)
      have hsecond := mul_le_mul_of_nonneg_left (h.trans hE) ha.le
      calc
        _ ≤ C * (a * energy a D j e + a * energy a D j e) :=
          mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC
        _ = 2*C*a * energy a D j e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right chooseScale hQ
  obtain ⟨w, hw⟩ := one
  refine ⟨w, hw, ?_⟩
  rw [← Real.sqrt_mul hA]
  exact (Real.le_sqrt (dist_nonneg) (mul_nonneg hA hQ)).mpr (common w hw)

/-- A discrete improvement step, including existence (not a preselected sequence). -/
def Improves (Q : ℕ → V → ℝ) (ε q C : ℝ) : Prop :=
  ∀ j v, Q j v ≤ ε → ∃ w, Q (j+1) w ≤ q^2 * Q j v ∧
    dist v w ≤ C * √(Q j v)

/-- Pick directions successively and verify that the threshold is never lost. -/
theorem iterate {Q : ℕ → V → ℝ} {ε q C b : ℝ} {u : V}
    (hq : 0 ≤ q) (hq1 : q < 1) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hε : b^2 ≤ ε) (hu : Q 0 u ≤ b^2) (step : Improves Q ε q C) :
    ∃ v : ℕ → V, v 0 = u ∧ (∀ j, Q j (v j) ≤ (b * q^j)^2) ∧
      ∀ j, dist (v j) (v (j+1)) ≤ C*b * q^j := by
  classical
  have total : ∀ j w, ∃ z, Q j w ≤ ε →
      Q (j+1) z ≤ q^2 * Q j w ∧ dist w z ≤ C * √(Q j w) := by
    intro j w
    by_cases h : Q j w ≤ ε
    · obtain ⟨z, hz⟩ := step j w h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨w, fun h' => (h h').elim⟩
  choose next hnext using total
  let v : ℕ → V := Nat.rec u next
  have go (j : ℕ) (h : Q j (v j) ≤ (b*q^j)^2) :
      Q (j+1) (v (j+1)) ≤ q^2 * Q j (v j) ∧
      dist (v j) (v (j+1)) ≤ C * √(Q j (v j)) := by
    apply hnext j (v j)
    apply h.trans
    apply le_trans _ hε
    have hj : q^j ≤ 1 := pow_le_one₀ hq hq1.le
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hb hj) _
  have decay (j : ℕ) : Q j (v j) ≤ (b*q^j)^2 := by
    induction j with
    | zero => simpa [v] using hu
    | succ j ih =>
      calc
        _ ≤ _ := (go j ih).1
        _ ≤ q^2 * (b*q^j)^2 := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = _ := by ring
  refine ⟨v, rfl, decay, fun j => ?_⟩
  calc
    _ ≤ _ := (go j (decay j)).2
    _ ≤ C * (b*q^j) := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨by positivity, decay j⟩) hC
    _ = _ := by ring

/-- The limit and the quantitative tail bound are both needed for Hölder control. -/
theorem limit_bound [CompleteSpace V] {q L : ℝ} {v : ℕ → V}
    (hq : q < 1) (h : ∀ j, dist (v j) (v (j+1)) ≤ L * q^j) :
    ∃ N, Tendsto v atTop (𝓝 N) ∧ ∀ j, dist (v j) N ≤ L * q^j / (1-q) := by
  obtain ⟨N, hN⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q L hq h)
  exact ⟨N, hN, dist_le_of_le_geometric_of_tendsto q L hq h hN⟩

/-- Locate an arbitrary normalized radius, without restricting it to the grid. -/
theorem scale {a γ t : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < γ)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ j : ℕ, a^(j+1) < t ∧ t ≤ a^j ∧ (a^γ)^j ≤ t^γ / a^γ := by
  obtain ⟨j, hj, htj⟩ := exists_nat_pow_near_of_lt_one ht ht1 ha ha1
  refine ⟨j, hj, htj, (le_div_iff₀ (Real.rpow_pos_of_pos ha γ)).mpr ?_⟩
  rw [← pow_succ, ← Real.rpow_mul_natCast ha.le, mul_comm γ,
      Real.rpow_natCast_mul ha.le]
  exact Real.rpow_le_rpow (by positivity) hj.le hg.le

variable {X : Type*} [MetricSpace X] [Zero V]

/-- Abstract reduced boundary in a space X of boundary points.
M x t stands for the average outer normal in B_t(x). -/
def reduced (M : X → ℝ → V) : Set X :=
  {x | ∃ v : V, dist v 0 = 1 ∧ Tendsto (M x) (𝓝[>] (0 : ℝ)) (𝓝 v)}

/-- Local inputs. The excess function on non-unit vectors is extended above ε.
The last inequality is the common-ball estimate: B_t(z) lies inside
the cylinder of radius 2 a^j at x. These are hypotheses, not axioms. -/
structure Patch (M : X → ℝ → V) (S : Set X) (γ : ℝ) (R : ℝ := 1) where
  hR : 0 < R
  a : ℝ
  D : ℝ
  b : ℝ
  ε : ℝ
  C : ℝ
  u : V
  e : X → ℕ → V → ℝ
  ha : 0 < a
  ha1 : a < 1
  hg : 0 < γ
  hg1 : γ < 1/2
  hD : 0 ≤ D
  hb : 0 ≤ b
  hC : 0 ≤ C
  small : b^2 ≤ ε
  start : ∀ x ∈ S, energy a D 0 (e x 0 u) ≤ b^2
  unit : ∀ x ∈ S, ∀ j w, energy a D j (e x j w) ≤ ε → dist w 0 = 1
  tilt : ∀ x ∈ S, ∀ j w, energy a D j (e x j w) ≤ ε →
    ∃ z, e x (j+1) z ≤ (a^γ)^2 * energy a D j (e x j w) ∧
      dist w z ≤ C * √(energy a D j (e x j w))
  compare : ∀ x ∈ S, ∀ z ∈ S, ∀ (j : ℕ) (w : V) (t : ℝ),
    energy a D j (e x j w) ≤ ε →
    R*a^(j+1) < t → t ≤ R*a^j → dist x z ≤ t →
    dist (M z t) w ≤ C * √(energy a D j (e x j w))

namespace Patch
variable {M : X → ℝ → V} {S : Set X} {γ R : ℝ} (p : Patch M S γ R)

def bound : ℝ := (p.C*p.b + p.C*p.b / (1-p.a^γ)) / p.a^γ / R^γ

theorem bound_nonneg : 0 ≤ p.bound := by
  have := p.hC
  have := p.hb
  have := p.ha
  have := sub_pos.mpr (Real.rpow_lt_one p.ha.le p.ha1 p.hg)
  have := p.hR
  unfold bound
  positivity

/-- The same limiting direction controls averages with nearby centers. -/
theorem normal [CompleteSpace V] {x : X} (hx : x ∈ S) (p : Patch M S γ R) :
    ∃ N : V, dist N 0 = 1 ∧ ∀ z ∈ S, ∀ t : ℝ, 0 < t → t ≤ R → dist x z ≤ t →
      dist (M z t) N ≤ p.bound * t^γ := by
  let q := p.a ^ γ
  let Q := fun j w => energy p.a p.D j (p.e x j w)
  have hq : 0 < q := Real.rpow_pos_of_pos p.ha _
  have hq1 : q < 1 := Real.rpow_lt_one p.ha.le p.ha1 p.hg
  have step : Improves Q p.ε q p.C := by
    intro j w h
    obtain ⟨z, hz, hd⟩ := p.tilt x hx j w h
    exact ⟨z, energy_step p.ha p.ha1 p.hg1 p.hD hz, hd⟩
  obtain ⟨v, _, decay, turns⟩ :=
    iterate (Q := Q) (u := p.u) hq.le hq1 p.hb p.hC p.small (p.start x hx) step
  obtain ⟨N, hN, tail⟩ := limit_bound hq1 turns
  have smallAt (j : ℕ) : Q j (v j) ≤ p.ε :=
    (decay j).trans ((pow_le_pow_left₀ (mul_nonneg p.hb (pow_nonneg hq.le j))
      (mul_le_of_le_one_right p.hb (pow_le_one₀ hq.le hq1.le)) 2).trans p.small)
  refine ⟨N, ?_, ?_⟩
  · exact (isClosed_sphere (x := (0 : V)) (ε := 1)).mem_of_tendsto hN
      (Eventually.of_forall fun j => p.unit x hx j (v j) (smallAt j))
  intro z hz t ht ht1 hd
  obtain ⟨j, hj, htj, hscale⟩ := scale p.ha p.ha1 p.hg (div_pos ht p.hR)
    ((div_le_one p.hR).mpr ht1)
  have hl := (lt_div_iff₀' p.hR).mp hj
  have hu := (div_le_iff₀' p.hR).mp htj
  have hcomp := p.compare x hx z hz j (v j) t (smallAt j) hl hu hd
  have hs : √(Q j (v j)) ≤ p.b * q^j :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg p.hb (pow_nonneg hq.le _), decay j⟩
  have hc := p.hC
  have hb := p.hb
  have hq' := sub_pos.mpr hq1
  calc
    dist (M z t) N ≤ _ := dist_triangle _ (v j) _
    _ ≤ p.C * (p.b*q^j) + p.C*p.b*q^j/(1-q) :=
      add_le_add (hcomp.trans (mul_le_mul_of_nonneg_left hs hc)) (tail j)
    _ = (p.C*p.b + p.C*p.b/(1-q)) * q^j := by ring
    _ ≤ (p.C*p.b + p.C*p.b/(1-q)) * ((t/R)^γ/q) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by rw [Real.div_rpow ht.le p.hR.le]; unfold bound; dsimp [q]; ring

/-- Simultaneous local unit normal field. Distances are normalized by the patch scale. -/
theorem regular [CompleteSpace V] (p : Patch M S γ R) :
    ∃ N : S → V, (∀ x : S, dist (N x) 0 = 1 ∧
      Tendsto (M x) (𝓝[>] (0 : ℝ)) (𝓝 (N x))) ∧
      ∀ x y : S, dist x y ≤ R →
        dist (N x) (N y) ≤ 2 * p.bound * dist x y ^ γ := by
  have this := fun x : S => p.normal x.property
  choose N hunit hN using this
  refine ⟨N, fun x => ⟨hunit x, ?_⟩, ?_⟩
  · have hpow : Tendsto (fun t : ℝ => p.bound * t^γ) (𝓝[>] 0) (𝓝 0) := by
      have hp := (Real.continuousAt_rpow_const 0 γ (Or.inr p.hg.le)).tendsto
      simpa [Real.zero_rpow p.hg.ne'] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (hp.const_mul p.bound)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hpow.eventually (gt_mem_nhds hε), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < R from p.hR))] with t ht ht0 ht1
    exact (hN x x x.property t ht0 (mem_Iio.mp ht1).le (by simpa using (mem_Ioi.mp ht0).le)).trans_lt ht
  · intro x y hd
    by_cases h : x = y
    · subst y
      simp [Real.zero_rpow p.hg.ne']
    have hd0 := dist_pos.mpr h
    have hx := hN x y y.property (dist x y) hd0 hd le_rfl
    have hy := hN y y y.property (dist x y) hd0 hd (by simpa using hd0.le)
    calc
      dist (N x) (N y) ≤ _ := dist_triangle_left _ _ (M y (dist x y))
      _ ≤ _ := (add_le_add hx hy).trans (by apply le_of_eq; ring)

theorem subset_reduced [CompleteSpace V] (p : Patch M S γ R) : S ⊆ reduced M := by
  obtain ⟨N, hN, _⟩ := p.regular
  exact fun x hx => ⟨N ⟨x,hx⟩, hN ⟨x,hx⟩⟩

end Patch

/-- Take X to be the boundary with its induced topology. Local initialization
comes from vanishing excess at each reduced point and cylinder inclusion. -/
theorem reduced_open [CompleteSpace V] {M : X → ℝ → V} {γ : ℝ}
    (loc : ∀ x ∈ reduced M, ∃ S ∈ 𝓝 x, Nonempty (Patch M S γ)) :
    IsOpen (reduced M) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨S, hS, ⟨p⟩⟩ := loc x hx
  exact mem_of_superset hS p.subset_reduced

section NullSet
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.SeparableSpace X]

set_option maxHeartbeats 800000 in
/-- Transfer nullity using the lower perimeter density, with 10^d absorbed in K.
The cutoff radius may vary from point to point. -/
theorem null_of_density {μ : Measure X} [μ.OuterRegular] {S : Set X}
    {d : ℝ} (hd : 0 ≤ d) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hzero : μ S = 0)
    (lower : ∀ x ∈ S, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (ENNReal.ofReal (10*r))^d ≤ K * μ (closedBall x r)) :
    μH[d] S = 0 := by
  classical
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have limδ : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
    simpa [δ] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hSU hU hμU using fun n =>
    S.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal (δ n))
      (by rw [hzero]; exact ENNReal.ofReal_pos.mpr (hδ n))
  have pick (n : ℕ) (x : S) : ∃ r : ℝ, 0 < r ∧ r ≤ δ n / 10 ∧
      closedBall (x : X) r ⊆ U n ∧
      (ENNReal.ofReal (10*r))^d ≤ K * μ (closedBall (x : X) r) := by
    obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
      ((hU n).mem_nhds (hSU n x.property))
    have he : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min ρ (δ n / 10) :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
        (lt_min hρ (div_pos (hδ n) (by norm_num))))
    obtain ⟨r, hlow, hlt, hpos⟩ :=
      ((lower x x.property).and (he.and self_mem_nhdsWithin)).exists
    exact ⟨r, hpos, (lt_min_iff.mp hlt).2.le,
      (closedBall_subset_closedBall (lt_min_iff.mp hlt).1.le).trans hsub, hlow⟩
  choose r hr hrδ hinside hlow using pick
  choose u _hu dis covers using fun n =>
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (univ : Set S) (fun x => (x : X)) (r n) (δ n / 10)
      (fun x _ => hrδ n x) 5 (by norm_num)
  haveI count (n : ℕ) : Countable (u n) :=
    ((dis n).countable_of_nonempty_interior (fun x _ =>
      ⟨(x : X), ball_subset_interior_closedBall (mem_ball_self (hr n x))⟩)).to_subtype
  let B (n : ℕ) (i : u n) := closedBall (i.val : X) (r n i.val)
  let T (n : ℕ) (i : u n) := closedBall (i.val : X) (5 * r n i.val)
  have diam (n : ℕ) (i : u n) :
      EMetric.diam (T n i) ≤ ENNReal.ofReal (10 * r n i.val) := by
    apply EMetric.diam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    apply (dist_triangle_right x y (i.val : X)).trans
    exact (add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)).trans (by
      apply le_of_eq; ring)
  have small (n : ℕ) (i : u n) : EMetric.diam (T n i) ≤ ENNReal.ofReal (δ n) :=
    (diam n i).trans (ENNReal.ofReal_le_ofReal (by linarith [hrδ n i.val]))
  have cover (n : ℕ) : S ⊆ ⋃ i, T n i := by
    intro x hx
    obtain ⟨z, hz, hsub⟩ := covers n ⟨x,hx⟩ (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩, hsub (mem_closedBall_self (hr n ⟨x,hx⟩).le)⟩
  have cost (n : ℕ) :
      (∑' i, EMetric.diam (T n i) ^ d) ≤ K * ENNReal.ofReal (δ n) := by
    have hdj : Pairwise (Function.onFun Disjoint (B n)) :=
      Set.Pairwise.subtype _ _ (dis n)
    calc
      _ ≤ ∑' i, K * μ (B n i) := ENNReal.tsum_le_tsum fun i =>
        (ENNReal.rpow_le_rpow (diam n i) hd).trans (hlow n i.val)
      _ = K * μ (⋃ i, B n i) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hdj (fun _ => isClosed_closedBall.measurableSet)]
      _ ≤ _ := by
        have hsub : (⋃ i, B n i) ⊆ U n := iUnion_subset fun i => hinside n i.val
        have hle : μ (⋃ i, B n i) ≤ ENNReal.ofReal (δ n) :=
          (measure_mono hsub).trans (hμU n).le
        exact mul_le_mul_left' hle K
  have limK := ENNReal.Tendsto.const_mul (a := K) limδ (Or.inr hK)
  apply le_zero_iff.mp
  apply (hausdorffMeasure_le_liminf_tsum d S _ limδ T
    (Eventually.of_forall small) (Eventually.of_forall cover)).trans
  exact (liminf_le_liminf (Eventually.of_forall cost)).trans
    (by rw [limK.liminf_eq, mul_zero])
end NullSet
end Maggi

namespace Maggi

section Chart
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [NormedSpace ℝ B] in
private theorem modulus_limit (x : B) {γ : ℝ} (hg : 0 < γ) (L : ℝ) :
    Tendsto (fun y => L * dist y x ^ γ) (𝓝 x) (𝓝 0) := by
  have h : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_id
  have hp := (Real.continuousAt_rpow_const 0 γ (Or.inr hg.le)).tendsto
  simpa [Function.comp_def, Real.zero_rpow hg.ne'] using (hp.comp h).const_mul L

/-- The ordinary Mathlib Fréchet derivative, with a uniform Hölder bound. -/
def GraphRegular (u : B → ℝ) (U : Set B) (γ : ℝ) : Prop :=
  ContDiffOn ℝ 1 u U ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ U, ∀ y ∈ U,
    dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ L * dist x y ^ γ

/-- The geometric cone estimates are explicit inputs. P is horizontal projection,
h is height, and slope sends the normal to the slope of its orthogonal plane.
No derivative, preliminary smoothness or single-valued height is assumed. -/
structure ConeData {Y V : Type*} [MetricSpace Y] [MetricSpace V]
    (N : Y → V) (P : Y → B) (h : Y → ℝ) where
  small : ∀ x y : Y, dist x y ≤ 1
  baseOpen : IsOpen (range P)
  separation : ∀ x y, dist x y ≤ 2 * dist (P x) (P y)
  slope : V → (B →L[ℝ] ℝ)
  L : ℝ
  hL : 0 ≤ L
  slopeLip : ∀ x y, dist (slope (N x)) (slope (N y)) ≤ L * dist (N x) (N y)
  cone : ∀ x y (ω : ℝ), 0 ≤ ω →
    (∀ z, dist x z ≤ 4 * dist (P y) (P x) → dist (N x) (N z) ≤ ω) →
    ‖h y - h x - slope (N x) (P y - P x)‖ ≤ L * ω * ‖P y - P x‖

theorem graph_of_cones {Y V : Type*} [MetricSpace Y] [MetricSpace V]
    [Nonempty Y] {N : Y → V} {P : Y → B} {h : Y → ℝ}
    {γ C : ℝ} (hg : 0 < γ) (hC : 0 ≤ C) (g : ConeData N P h)
    (hn : ∀ x y, dist x y ≤ 1 → dist (N x) (N y) ≤ C * dist x y ^ γ) :
    ∃ u : B → ℝ, (∀ x, u (P x) = h x) ∧ GraphRegular u (range P) γ := by
  let f := Function.invFun P
  have hf : ∀ x ∈ range P, P (f x) = x := fun _ hx => Function.invFun_eq hx
  let u := h ∘ f
  let A := g.slope ∘ N ∘ f
  have hL := g.hL
  have osc (x y : B) (hx : x ∈ range P) (hy : y ∈ range P)
      (z : Y) (hz : dist (f x) z ≤ 4 * dist (P (f y)) (P (f x))) :
      dist (N (f x)) (N z) ≤ C * (4:ℝ)^γ * dist y x ^ γ := by
    rw [hf x hx, hf y hy] at hz
    apply (hn _ _ (g.small _ _)).trans
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) dist_nonneg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hz hg.le) hC
  have du (x : B) (hx : x ∈ range P) : HasFDerivAt u (A x) x := by
    rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [g.baseOpen.mem_nhds hx,
      (modulus_limit x hg (g.L * (C * (4:ℝ)^γ))).eventually (gt_mem_nhds hε)] with y hy he
    have hr := g.cone (f x) (f y) _ (by positivity) (osc x y hx hy)
    rw [hf x hx, hf y hy, ← mul_assoc g.L] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (mem_Iio.mp he).le (norm_nonneg _))
  have holder (x : B) (hx : x ∈ range P) (y : B) (hy : y ∈ range P) :
      dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ g.L * (C * (4:ℝ)^γ) * dist x y ^ γ := by
    rw [(du x hx).fderiv, (du y hy).fderiv]
    have hz := g.separation (f x) (f y)
    rw [dist_comm (P (f x))] at hz
    have hxy := osc x y hx hy (f y) (hz.trans (by linarith [dist_nonneg (x := P (f y)) (y := P (f x))]))
    rw [dist_comm y x] at hxy
    rw [mul_assoc g.L]
    exact (g.slopeLip _ _).trans (mul_le_mul_of_nonneg_left hxy hL)
  refine ⟨u, ?_, ?_, g.L * (C * (4:ℝ)^γ), by positivity, holder⟩
  · intro x
    have he := g.separation (f (P x)) x
    rw [hf _ (mem_range_self x), dist_self, mul_zero] at he
    exact congrArg h (dist_le_zero.mp he)
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen g.baseOpen]
    refine ⟨fun x hx => (du x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    intro x hx
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds (modulus_limit x hg (g.L * (C * (4:ℝ)^γ))))
      (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.mono self_mem_nhdsWithin fun y hy => holder y hy x hx)

end Chart
end Maggi

namespace Maggi
open MeasureTheory
open scoped ENNReal

variable {X V B : Type*} [MetricSpace X] [MetricSpace V] [CompleteSpace V] [Zero V]
variable [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- In the application X is the boundary in A with its induced metric,
B the horizontal space. Coordinates must preserve Euclidean squared distance. -/
def EuclideanSplit {Y : Type*} [MetricSpace Y] (P : Y → B) (h : Y → ℝ) : Prop :=
  ∀ x y, dist x y ^ 2 = dist (P x) (P y) ^ 2 + (h x - h y)^2

/-- Geometric input, prior to proving any differentiability of the graph.
The cone estimates are only required for the actual limiting normals. -/
def LocalInput (M : X → ℝ → V) (γ : ℝ) (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] : Prop :=
  ∀ x ∈ reduced M, ∃ S ∈ 𝓝 x, Nonempty (Patch M S γ) ∧
    ∃ (P : S → B) (h : S → ℝ), EuclideanSplit P h ∧
      ∀ N : S → V, (∀ z : S, dist (N z) 0 = 1 ∧
        Tendsto (M z) (𝓝[>] (0 : ℝ)) (𝓝 (N z))) → Nonempty (ConeData N P h)

/-- A local chart on the actual boundary, not only on a dense subset of it. -/
def GraphAt (x : X) (γ : ℝ) (B : Type*) [NormedAddCommGroup B]
    [NormedSpace ℝ B] : Prop :=
  ∃ S ∈ 𝓝 x, ∃ (P : S → B) (h : S → ℝ) (u : B → ℝ),
    EuclideanSplit P h ∧ IsOpen (range P) ∧
    (∀ y, u (P y) = h y) ∧ GraphRegular u (range P) γ

/-- Conditional form of Maggi 21.8 for a fixed exponent. The perimeter
comparison -> local geometric input and density steps are NOT asserted here. -/
theorem regularity_of_inputs [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] {M : X → ℝ → V} {γ : ℝ}
    (localData : LocalInput M γ B)
    {μ : Measure X} [μ.OuterRegular] {d : ℝ} (hd : 0 ≤ d)
    {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (concentrated : μ (reduced M)ᶜ = 0)
    (density : ∀ x ∈ (reduced M)ᶜ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      (ENNReal.ofReal (10*r))^d ≤ K * μ (closedBall x r)) :
    (∀ x ∈ reduced M, GraphAt x γ B) ∧
    IsOpen (reduced M) ∧ μH[d] (reduced M)ᶜ = 0 := by
  refine ⟨?_, reduced_open (γ := γ) ?_, null_of_density hd hK concentrated density⟩
  · intro x hx
    obtain ⟨S, hS, ⟨p⟩, P, h, split, cones⟩ := localData x hx
    haveI : Nonempty S := ⟨⟨x, mem_of_mem_nhds hS⟩⟩
    obtain ⟨N, hN, hholder⟩ := p.regular
    obtain ⟨g⟩ := cones N hN
    obtain ⟨u, hu, hreg⟩ :=
      graph_of_cones p.hg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.bound_nonneg) g hholder
    exact ⟨S, hS, P, h, u, split, g.baseOpen, hu, hreg⟩
  · intro x hx
    obtain ⟨S, hS, hpatch, _⟩ := localData x hx
    exact ⟨S, hS, hpatch⟩

end Maggi
