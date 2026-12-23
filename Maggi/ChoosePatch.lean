import Maggi.PatchLimit
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ σ : Measure E}
  [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure σ] [dx.IsAddHaarMeasure]
  {K A F G H : Set E} {ν η X : E → E} {C : ℝ}

variable {u φ : E → ℝ} {S : Set E} {d L e t b : ℝ}
open Real


theorem expense_pos (dx μ σ : Measure E) [dx.IsAddHaarMeasure]
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure σ] (hk : IsCompact K) (S : Set E)
    (hl : 0 < L) (hd : 0 < d) (hu : ContDiff ℝ 1 u) (t : ℝ) :
    0 ≤ expense dx μ σ K S L d u t := by
  have he := integral_mono (μ := μ.restrict K)
    ((blend_smooth d t hu).continuous.continuousOn.integrableOn_compact hk)
    (show IntegrableOn (fun _ => (1:ℝ)) K μ from integrableOn_const.mpr (.inr hk.measure_lt_top))
    (fun _ => smoothTransition.le_one _)
  rw [setIntegral_const,smul_eq_mul,mul_one] at he
  exact add_nonneg (add_nonneg (sub_nonneg.mpr he) (integral_nonneg fun _ =>
    smoothTransition.nonneg _)) (mul_nonneg hl.le (integral_nonneg fun _ => rate_positive hd _ _))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem blend_supp (ht : 0 < t) (hd : 0 < d) (ha : ∀ y, u y ≤ φ y) :
    tsupport (blend d u t) ⊆ tsupport φ := by
  apply closure_mono
  intro y hy h
  have q : φ y = 0 := h
  exact hy (smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (show u y-t ≤ 0 by linarith [ha y]) hd.le))

theorem choose_patch (h : Represents dx A F μ ν) (p : Represents dx A H σ η)
    (hk : IsCompact (tsupport φ)) (ki : tsupport φ ⊆ A)
    (hl : 0 < L) (hc : Continuous φ) (hb : ∀ y, φ y ∈ Icc (0:ℝ) 1)
    (lip : ∀ y z, |φ y-φ z| ≤ L*dist y z) :
    ∃ t : ℝ, 0 < t ∧ ∀ X : E → E, ContDiff ℝ 1 X → HasCompactSupport X →
      ∀ b : ℝ, 0 ≤ b → (∀ y ∈ tsupport φ, ‖X y‖ ≤ b) →
      patchCost dx μ ν X F (joint F H φ t) (tsupport φ) ≤
        budget μ σ (tsupport φ) L φ (dx.real ((F ∆ H) ∩ tsupport φ))*b := by
  let K := tsupport φ
  let S := (F ∆ H) ∩ K
  let d := fun n => (moll (E := E) n).rOut
  let e := fun n => (2*L+1)*d n
  let u := fun n y => smoothen dx (moll n) φ y - L*d n
  have hd (n) : 0 < d n := (moll n).rOut_pos
  have lim : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using (moll_lim (E := E)).const_mul (2*L+1)
  have hm (n) := moll_lip dx (moll n) hl hc lip
  have hu (n) : ContDiff ℝ 1 (u n) := (hm n).1.sub contDiff_const
  have du (n y) : ‖fderiv ℝ (u n) y‖ ≤ L := by
    unfold u
    rw [(((hm n).1.differentiable le_rfl y).hasFDerivAt.sub_const _).fderiv]
    exact (hm n).2.2 y
  have ha (n y) : φ y - e n + d n ≤ u n y ∧ u n y ≤ φ y := by
    have hq : |smoothen dx (moll n) φ y - φ y| ≤ L*d n := (hm n).2.1 y
    unfold u e
    constructor <;> linarith [abs_le.mp hq]
  let C := budget μ σ K L φ (dx.real S)
  let f := fun n => expense dx μ σ K S L (d n) (u n)
  have avg (n) := expense_average dx μ σ hk (show S ⊆ K from inter_subset_right)
    hl (hd n) hc hb (hu n).continuous (ha n)
  have cl : Tendsto (fun n => C + μ.real K * e n) atTop (𝓝 C) := by
    simpa using (lim.const_mul (μ.real K)).const_add C
  obtain ⟨t,ht,hf⟩ := select_level f (fun n => (avg n).1)
    (fun n => expense_pos dx μ σ hk S hl (hd n) (hu n)) cl (fun n => (avg n).2)
  refine ⟨t,ht,?_⟩
  intro X cx sx b h0 hx
  let a := fun n => blend (d n) (u n) t
  have ev (y : E) : ∀ᶠ n in atTop, a n y = if t < φ y then 1 else 0 := by
    by_cases hy : t < φ y
    · filter_upwards [lim.eventually_lt_const (sub_pos.mpr hy)] with n hn
      rw [if_pos hy]
      exact smoothTransition.one_of_one_le ((le_div_iff₀ (hd n)).mpr
        (show 1*d n ≤ u n y-t by linarith [(ha n y).1]))
    filter_upwards with n
    rw [if_neg hy]
    exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((ha n y).2.trans (not_lt.mp hy))) (hd n).le)
  have lt := mixed_limit (μ := μ) (dx := dx) (K := K) (ν := ν)
    h.measurableSet p.measurableSet hc cx sx a
    (fun n => (blend_smooth _ _ (hu n)).continuous)
    (fun _ _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩) ev
  have cmp (n) : mixed dx μ F H K ν X (a n) ≤ f n t * b :=
    mixed_bound h p hk ki cx sx hx (hd n) (hu n) (du n)
      (blend_supp ht (hd n) (fun y => (ha n y).2))
  have lim' : Tendsto (fun n => (C + d n)*b) atTop (𝓝 (C*b)) := by
    simpa using ((moll_lim (E := E)).const_add C).mul_const b
  apply ge_of_tendsto lim'
  filter_upwards with n
  by_contra! bad
  obtain ⟨k,hq,hs⟩ := ((hf _ (lt_add_of_pos_right C (hd n))).and_eventually
    (lt.eventually_const_lt bad)).exists
  exact not_le.mpr hs ((cmp k).trans (mul_le_mul_of_nonneg_right hq.le h0))

end Maggi.Water
