import Maggi.TestVolume
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx : Measure E} [dx.IsAddHaarMeasure]
  {F G : Set E} {x : E} {r : ℝ}

omit [dx.IsAddHaarMeasure] in
private theorem part_bound {S K : Set E} {g : E → ℝ} (hm : MeasurableSet S)
    (hf : dx S ≠ ⊤) (hs : Integrable g dx) (hk : IsCompact K) (inc : K ⊆ S)
    (one : ∀ y ∈ K, g y = 1) (low : ∀ y, -1 ≤ g y) :
    dx.real S - 2*dx.real (S \ K) ≤ ∫ y in S, g y ∂dx := by
  have eq : S = K ∪ (S \ K) := by tauto_set
  have hmk := hm.diff hk.measurableSet
  have h₀ := measureReal_diff inc hk.measurableSet hf
  have hl := setIntegral_mono_on (integrableOn_const.mpr (.inr
    ((measure_mono diff_subset).trans_lt (lt_top_iff_ne_top.mpr hf))) :
    IntegrableOn (fun _ => (-1:ℝ)) (S \ K) dx) hs.integrableOn hmk (fun y _ => low y)
  rw [setIntegral_const,smul_eq_mul] at hl
  conv_rhs => rw [eq,setIntegral_union (by exact disjoint_sdiff_right) hmk
    hs.integrableOn hs.integrableOn,setIntegral_congr_fun hk.measurableSet one,
    setIntegral_const,smul_eq_mul,mul_one]
  linarith

set_option maxHeartbeats 700000 in
theorem variation_of_tests (hf : MeasurableSet F) (hg : MeasurableSet G)
    (inc : F ∆ G ⊆ ball x r) {c : ℝ}
    (test : ∀ f : E → ℝ, ContDiff ℝ 1 f → Function.support f ⊆ ball x r →
      (∀ y, |f y| ≤ 1) → (∫ y in G, f y ∂dx) - ∫ y in F, f y ∂dx ≤ c) :
    dx.real (F ∆ G) ≤ c := by
  by_contra! bad
  let ε := (dx.real (F ∆ G) - c)/4
  have hp : 0 < ε := by unfold ε; linarith
  have finite : dx (F ∆ G) ≠ ⊤ := ((measure_mono inc).trans_lt measure_ball_lt_top).ne
  have fi : dx (F \ G) ≠ ⊤ := ne_top_of_le_ne_top finite (measure_mono (fun _ hy => .inl hy))
  have gi : dx (G \ F) ≠ ⊤ := ne_top_of_le_ne_top finite (measure_mono (fun _ hy => .inr hy))
  obtain ⟨K,ki,kc,ke⟩ := (hf.diff hg).exists_isCompact_diff_lt fi (ENNReal.ofReal_pos.mpr hp).ne'
  obtain ⟨J,ji,jc,je⟩ := (hg.diff hf).exists_isCompact_diff_lt gi (ENNReal.ofReal_pos.mpr hp).ne'
  have kle : dx.real ((F \ G) \ K) < ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_le_ne_top fi (measure_mono diff_subset))).mp ke
  have jle : dx.real ((G \ F) \ J) < ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_le_ne_top gi (measure_mono diff_subset))).mp je
  obtain ⟨p,pc,pb,po,pz⟩ := compact_cutoff jc (isOpen_ball.inter kc.isClosed.isOpen_compl)
    (fun y hy => ⟨inc (.inr (ji hy)),fun hz => (ji hy).2 (ki hz).1⟩)
  obtain ⟨q,qc,qb,qo,qz⟩ := compact_cutoff kc (isOpen_ball.inter jc.isClosed.isOpen_compl)
    (fun y hy => ⟨inc (.inl (ki hy)),fun hz => (ki hy).2 (ji hz).1⟩)
  let f := fun y => p y - q y
  have sc : Function.support f ⊆ ball x r := by
    intro y hy
    by_contra hn
    exact hy (by simp [f,pz y (fun h => hn h.1),qz y (fun h => hn h.1)])
  have fc : ContDiff ℝ 1 f := pc.sub qc
  have fb (y : E) : |f y| ≤ 1 := by
    unfold f
    rw [abs_le]
    constructor <;> linarith [(pb y).1,(pb y).2,(qb y).1,(qb y).2]
  have hi : Integrable f dx := fc.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
      (sc.trans ball_subset_closedBall))
  have a := part_bound (hg.diff hf) gi hi jc ji
    (fun y hy => by simp [f,po y hy,qz y (fun h => h.2 hy)]) (fun y => (abs_le.mp (fb y)).1)
  have b := part_bound (hf.diff hg) fi hi.neg kc ki
    (fun y hy => by simp [f,qo y hy,pz y (fun h => h.2 hy)])
    (fun y => by simpa using neg_le_neg (abs_le.mp (fb y)).2)
  simp only [Pi.neg_apply,integral_neg] at b
  have tt := test f fc sc fb
  have eq (H : Set E) (hm : MeasurableSet H) (L : Set E) (hl : MeasurableSet L) :
      (∫ y in H, f y ∂dx) = (∫ y in H \ L, f y ∂dx) + ∫ y in H ∩ L, f y ∂dx := by
    have hd : Disjoint (H \ L) (H ∩ L) := disjoint_left.mpr fun _ u v => u.2 v.2
    have hu : (H \ L) ∪ (H ∩ L) = H := Set.diff_union_inter H L
    have z := setIntegral_union hd (hm.inter hl) hi.integrableOn hi.integrableOn
    rw [hu] at z
    exact z
  rw [eq G hg F hf,eq F hf G hg,inter_comm G F] at tt
  have le : dx.real (F ∆ G) ≤ dx.real (F \ G) + dx.real (G \ F) := measureReal_union_le _ _
  unfold ε at kle jle
  linarith only [le,a,b,tt,kle,jle]

end Maggi.Water
