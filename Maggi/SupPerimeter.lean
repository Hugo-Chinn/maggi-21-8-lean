import Maggi.Theorem218
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

/-! Independent supplement: the variation-supremum definition of perimeter.
LocalAgreement and Global218 use this local formulation. The distributional theorem is independent of it. -/

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Admissible fields for the variation of `F` in `U`. -/
def Admissible (U : Set E) (X : E → E) : Prop :=
  ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ U ∧ ∀ y, ‖X y‖ ≤ 1

/-- `P(F;U) = sup { ∫_F div X : X ∈ C¹_c(U;E), ‖X‖ ≤ 1 }`. -/
def supPerimeter (dx : Measure E) (F U : Set E) : ℝ≥0∞ :=
  ⨆ (X : E → E) (_ : Admissible U X),
    ENNReal.ofReal (∫ y in F, LinearMap.trace ℝ E (fderiv ℝ X y).toLinearMap ∂dx)

/-- Locally finite perimeter in `A`, stated only through the supremum over compact sets. -/
def LocFinitePerimeter (dx : Measure E) (A F : Set E) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ A → supPerimeter dx F K ≠ ⊤

variable {dx μ : Measure E} {ν : E → E} {A F U : Set E}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem supPerimeter_mono {V : Set E} (h : U ⊆ V) :
    supPerimeter dx F U ≤ supPerimeter dx F V :=
  iSup₂_le fun X hX => le_iSup₂_of_le X ⟨hX.1,hX.2.1,hX.2.2.1.trans h,hX.2.2.2⟩ le_rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Easy half of duality. -/
theorem supPerimeter_le [IsLocallyFiniteMeasure μ] (h : Represents dx A F μ ν)
    (sub : U ⊆ A) (fin : μ U ≠ ⊤) : supPerimeter dx F U ≤ μ U := by
  refine iSup₂_le fun X ⟨hc,hs,hu,hb⟩ => ?_
  rw [h.gaussGreen X hc hs (hu.trans sub), ← ENNReal.ofReal_toReal fin]
  apply ENNReal.ofReal_le_ofReal
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun y hy => by
    have : X y = 0 := by by_contra hn; exact hy (hu (subset_tsupport _ hn))
    simp [this])]
  refine (le_abs_self _).trans ?_
  have := norm_setIntegral_le_of_norm_le_const_ae (μ := μ) (s := U) (C := 1)
    (f := fun y => ⟪X y,ν y⟫) (lt_top_iff_ne_top.mpr fin) (by
      filter_upwards [ae_restrict_of_ae h.unit] with y hy
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hy,mul_one]; exact hb y))
  simpa [measureReal_def] using this

/-- Continuous compactly supported fields are dense in `L¹(μ;E)`. -/
theorem l1_dense [IsLocallyFiniteMeasure μ] {f : E → E} (hf : Integrable f μ) :
    ∀ ε : ℝ, 0 < ε → ∃ g : E → E, HasCompactSupport g ∧ (∫ y, ‖f y - g y‖ ∂μ) ≤ ε ∧
      Continuous g ∧ Integrable g μ := by
  refine Integrable.induction (P := fun f : E → E => ∀ ε : ℝ, 0 < ε → ∃ g : E → E,
    HasCompactSupport g ∧ (∫ y, ‖f y - g y‖ ∂μ) ≤ ε ∧ Continuous g ∧ Integrable g μ)
    ?_ ?_ ?_ ?_ hf
  · intro c s hs hfin ε he
    let a := ε/(2*(‖c‖+1))
    have ha : 0 < a := by positivity
    obtain ⟨K,ks,kc,ke⟩ := hs.exists_isCompact_diff_lt hfin.ne (ENNReal.ofReal_pos.mpr ha).ne'
    obtain ⟨V,sV,vo,vf,ve⟩ := hs.exists_isOpen_diff_lt hfin.ne (ENNReal.ofReal_pos.mpr ha).ne'
    obtain ⟨W,wo,kW,wV,wc⟩ := exists_open_between_and_isCompact_closure kc vo (ks.trans sV)
    obtain ⟨χ,cc,cb,c1,c0⟩ := compact_cutoff kc wo kW
    let g := fun y => χ y • c
    have gs : HasCompactSupport g := wc.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun y hy => by by_contra hn; exact hy (by simp [g,c0 y hn]))
    have gc : Continuous g := cc.continuous.smul continuous_const
    refine ⟨g,gs,?_,gc,gc.integrable_of_hasCompactSupport gs⟩
    let D := (V \ s) ∪ (s \ K)
    have dm : MeasurableSet D := (vo.measurableSet.diff hs).union (hs.diff kc.measurableSet)
    have dV : μ (V \ s) ≠ ⊤ := ve.ne_top
    have dK : μ (s \ K) ≠ ⊤ := ke.ne_top
    have df : μ D ≠ ⊤ := ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨dV.lt_top,dK.lt_top⟩)).ne
    have dr : μ.real D ≤ 2*a := by
      refine (measureReal_union_le _ _).trans ?_
      have h1 := ENNReal.toReal_lt_of_lt_ofReal ve
      have h2 := ENNReal.toReal_lt_of_lt_ofReal ke
      simp only [measureReal_def]
      linarith
    have pt (y : E) : ‖s.indicator (fun _ => c) y - g y‖ ≤ D.indicator (fun _ => ‖c‖) y := by
      have small (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖t • c‖ ≤ ‖c‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      by_cases hy : y ∈ s
      · by_cases hk : y ∈ K
        · have : ‖s.indicator (fun _ => c) y - g y‖ = 0 := by simp [g,hy,c1 y hk]
          rw [this]; exact indicator_nonneg (fun _ _ => norm_nonneg _) _
        · rw [indicator_of_mem (show y ∈ D from .inr ⟨hy,hk⟩),indicator_of_mem hy,
            show c - g y = (1-χ y) • c by simp [g,sub_smul]]
          exact small _ (by linarith [(cb y).2]) (by linarith [(cb y).1])
      · rw [indicator_of_not_mem hy,zero_sub,norm_neg]
        by_cases hv : y ∈ V
        · rw [indicator_of_mem (show y ∈ D from .inl ⟨hv,hy⟩)]
          exact small _ (cb y).1 (cb y).2
        · have : g y = 0 := by simp [g,c0 y (fun h => hv (wV (subset_closure h)))]
          rw [this,norm_zero]; exact indicator_nonneg (fun _ _ => norm_nonneg _) _
    have di : Integrable (D.indicator fun _ => ‖c‖) μ :=
      (integrable_indicator_iff dm).mpr (integrableOn_const.mpr (.inr df.lt_top))
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) di
      (Eventually.of_forall pt)).trans ?_
    rw [integral_indicator dm,setIntegral_const,smul_eq_mul]
    have e : 2*a*(‖c‖+1) = ε := by simp only [a]; field_simp; ring
    nlinarith [norm_nonneg c]
  · intro u v _ hu hv pu pv ε he
    obtain ⟨g,gs,ge,gc,gi⟩ := pu _ (half_pos he)
    obtain ⟨k,ks,ke,kc,ki⟩ := pv _ (half_pos he)
    refine ⟨g+k,gs.add ks,?_,gc.add kc,gi.add ki⟩
    have := integral_mono (μ := μ) ((hu.add hv).sub (gi.add ki)).norm
      ((hu.sub gi).norm.add (hv.sub ki).norm) (fun y => by
        change ‖u y + v y - (g y + k y)‖ ≤ ‖u y - g y‖ + ‖v y - k y‖
        rw [add_sub_add_comm]; exact norm_add_le _ _)
    refine this.trans ?_
    have e := integral_add (hu.sub gi).norm (hv.sub ki).norm
    simp only [Pi.sub_apply] at e
    change (∫ y, (‖u y - g y‖ + ‖v y - k y‖) ∂μ) ≤ ε
    rw [e]; linarith
  · apply isClosed_of_closure_subset
    intro u hu ε he
    obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp hu _ (half_pos he)
    obtain ⟨g,gs,ge,gc,gi⟩ := hv _ (half_pos he)
    refine ⟨g,gs,?_,gc,gi⟩
    have ui := L1.integrable_coeFn u
    have vi := L1.integrable_coeFn v
    have dd : (∫ y, ‖u y - v y‖ ∂μ) < ε/2 := by
      rw [dist_eq_norm,L1.norm_eq_integral_norm] at hd
      refine lt_of_eq_of_lt (integral_congr_ae ?_) hd
      filter_upwards [Lp.coeFn_sub u v] with y hy
      rw [hy]; rfl
    have := integral_mono (μ := μ) (ui.sub gi).norm ((ui.sub vi).norm.add (vi.sub gi).norm)
      (fun y => by
        change ‖u y - g y‖ ≤ ‖u y - v y‖ + ‖v y - g y‖
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _)
    refine this.trans ?_
    have e := integral_add (ui.sub vi).norm (vi.sub gi).norm
    simp only [Pi.sub_apply] at e
    change (∫ y, (‖u y - v y‖ + ‖v y - g y‖) ∂μ) ≤ ε
    rw [e]; linarith
  · intro u v e _ pu ε he
    obtain ⟨g,gs,ge,gc,gi⟩ := pu ε he
    refine ⟨g,gs,(integral_congr_ae ?_).trans_le ge,gc,gi⟩
    filter_upwards [e] with y hy
    rw [hy]

/-- Smooth unit fields approximate an a.e. unit field in `L¹`. -/
theorem smooth_approx [IsLocallyFiniteMeasure μ] (dx : Measure E) [dx.IsAddHaarMeasure]
    {f : E → E} (hf : Integrable f μ) (hb : ∀ᵐ y ∂μ, ‖f y‖ ≤ 1) {ε δ : ℝ}
    (he : 0 < ε) (hd : 0 < δ) :
    ∃ (g q : E → E), Integrable (fun y => ‖f y - g y‖) μ ∧ (∫ y, ‖f y - g y‖ ∂μ) ≤ ε ∧
      ContDiff ℝ 1 q ∧ (∀ y, ‖q y‖ ≤ 1) ∧
      ∀ᵐ y ∂μ, ‖f y - q y‖ ≤ 2*‖f y - g y‖ + 2*δ := by
  obtain ⟨g,gs,ge,gc,gi⟩ := l1_dense hf ε he
  let p := fun y => (max 1 ‖g y‖)⁻¹ • g y
  have hp (y) : 0 < max 1 ‖g y‖ := lt_max_of_lt_left one_pos
  have pc : Continuous p :=
    ((continuous_const.max gc.norm).inv₀ (fun y => (hp y).ne')).smul gc
  have pb (y) : ‖p y‖ ≤ 1 := by
    simp only [p,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (hp y)]
    rw [inv_mul_le_iff₀ (hp y),mul_one]
    exact le_max_right _ _
  have pg (y) : ‖g y - p y‖ ≤ max 1 ‖g y‖ - 1 := by
    have e : g y - p y = (1 - (max 1 ‖g y‖)⁻¹) • g y := by simp [p,sub_smul]
    have i : (max 1 ‖g y‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr i)]
    calc _ ≤ (1 - (max 1 ‖g y‖)⁻¹) * max 1 ‖g y‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr i)
      _ = _ := by rw [sub_mul,inv_mul_cancel₀ (hp y).ne',one_mul]
  have ps : HasCompactSupport p := gs.smul_left
  obtain ⟨r,hr,uc⟩ := Metric.uniformContinuous_iff.mp
    (ps.uniformContinuous_of_continuous pc) δ hd
  let b : ContDiffBump (0:E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let s := smoothen dx b p
  have sp (y) : ‖s y - p y‖ ≤ δ := by
    rw [← dist_eq_norm]
    exact ContDiffBump.dist_normed_convolution_le pc.aestronglyMeasurable
      (fun z hz => (uc (mem_ball.mp hz)).le)
  have sb (y) : ‖s y‖ ≤ 1+δ := by
    have := norm_add_le (s y - p y) (p y)
    rw [sub_add_cancel] at this
    linarith [sp y,pb y]
  have h1 : 0 < 1+δ := by linarith
  refine ⟨g,fun y => (1+δ)⁻¹ • s y,(hf.sub gi).norm,ge,
    contDiff_const.smul (smoothen_c1 b pc),?_,?_⟩
  · intro y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h1),inv_mul_le_iff₀ h1,mul_one]
    exact sb y
  filter_upwards [hb] with y hy
  have sq : ‖s y - (1+δ)⁻¹ • s y‖ ≤ δ := by
    have e : s y - (1+δ)⁻¹ • s y = (δ*(1+δ)⁻¹) • s y := by
      rw [show δ*(1+δ)⁻¹ = 1-(1+δ)⁻¹ by field_simp,sub_smul,one_smul]
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_assoc]
    refine mul_le_of_le_one_right hd.le ?_
    rw [inv_mul_le_iff₀ h1,mul_one]
    exact sb y
  have fg : max 1 ‖g y‖ - 1 ≤ ‖f y - g y‖ := by
    have := norm_sub_norm_le (g y) (f y)
    rw [norm_sub_rev] at this
    rcases max_cases 1 ‖g y‖ with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e]
    · simp
    · linarith
  have t1 := norm_add_le (f y - g y) (g y - p y)
  have t2 := norm_add_le (f y - p y) (p y - s y)
  have t3 := norm_add_le (f y - s y) (s y - (1+δ)⁻¹ • s y)
  rw [sub_add_sub_cancel] at t1 t2 t3
  rw [norm_sub_rev (p y)] at t2
  linarith [sp y,pg y]

/-- Hard half of duality: `μ U` is attained by smooth compactly supported fields. -/
theorem le_supPerimeter [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure]
    (h : Represents dx A F μ ν)
    (hU : IsOpen U) (sub : U ⊆ A) (fin : μ U ≠ ⊤) : μ U ≤ supPerimeter dx F U := by
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  let M := μ.real U
  have hM : 0 ≤ M := measureReal_nonneg
  have hη' : (0:ℝ) < η := hη
  let ε : ℝ := η/6
  let δ : ℝ := η/(6*(M+1))
  have he : 0 < ε := by positivity
  have hd : 0 < δ := by positivity
  have hdM : 2*δ*M ≤ η/3 := by
    have : δ*(M+1) = η/6 := by simp only [δ]; field_simp; ring
    nlinarith
  obtain ⟨K,kU,kc,ke⟩ := hU.measurableSet.exists_isCompact_diff_lt fin
    (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨V,vo,kV,vU,vc⟩ := exists_open_between_and_isCompact_closure kc hU kU
  obtain ⟨χ,cc,cb,c1,c0⟩ := compact_cutoff kc vo kV
  let f := U.indicator ν
  have fi : Integrable f μ := (integrable_indicator_iff hU.measurableSet).mpr
    (h.toPolar.integrable fin)
  have fb : ∀ᵐ y ∂μ, ‖f y‖ ≤ 1 := by
    filter_upwards [h.unit] with y hy
    exact (norm_indicator_le_norm_self _ _).trans hy.le
  obtain ⟨g,q,gi,ge,qc,qb,near⟩ := smooth_approx dx fi fb he hd
  let X := fun y => χ y • q y
  have xs : tsupport X ⊆ closure V := closure_mono fun y hy => by
    by_contra hn
    exact hy (by simp [X,c0 y hn])
  have xc : ContDiff ℝ 1 X := cc.smul qc
  have xk : HasCompactSupport X := vc.of_isClosed_subset (isClosed_tsupport _) xs
  have xb (y) : ‖X y‖ ≤ 1 := by
    simp only [X,norm_smul,Real.norm_eq_abs,abs_of_nonneg (cb y).1]
    exact mul_le_one₀ (cb y).2 (norm_nonneg _) (qb y)
  have adm : Admissible U X := ⟨xc,xk,xs.trans vU,xb⟩
  have flux : (∫ y, ⟪X y,ν y⟫ ∂μ) = ∫ y in U, ⟪X y,ν y⟫ ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have : X y = 0 := by by_contra hn; exact hy (vU (xs (subset_tsupport _ hn)))
      simp [this])).symm
  have xi : IntegrableOn (fun y => ⟪X y,ν y⟫) U μ :=
    (normal_int h.toPolar xc.continuous xk).integrableOn
  have oi : IntegrableOn (fun _ => (1:ℝ)) U μ :=
    integrableOn_const.mpr (.inr (lt_top_iff_ne_top.mpr fin))
  have ki : IntegrableOn ((U \ K).indicator fun _ => (1:ℝ)) U μ :=
    Integrable.indicator oi (hU.measurableSet.diff kc.measurableSet)
  have di : IntegrableOn (fun _ => 2*δ) U μ :=
    integrableOn_const.mpr (.inr (lt_top_iff_ne_top.mpr fin))
  have gu : IntegrableOn (fun y => 2*‖f y-g y‖) U μ := (gi.const_mul 2).integrableOn
  have cmp : (∫ y in U, (1 - ⟪X y,ν y⟫) ∂μ) ≤
      ∫ y in U, ((U \ K).indicator (fun _ => (1:ℝ)) y + (2*‖f y-g y‖+2*δ)) ∂μ := by
    refine integral_mono_ae (oi.sub xi) (ki.add (gu.add di)) ?_
    filter_upwards [ae_restrict_mem hU.measurableSet,ae_restrict_of_ae near,
      ae_restrict_of_ae h.unit] with y hy hn hu
    have fy : f y = ν y := indicator_of_mem hy _
    rw [fy] at hn
    have a : 1 - ⟪q y,ν y⟫ ≤ ‖ν y - q y‖ := by
      have := real_inner_le_norm (ν y - q y) (ν y)
      rwa [inner_sub_left,real_inner_self_eq_norm_sq,hu,mul_one,one_pow] at this
    have b : |⟪q y,ν y⟫| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hu,mul_one]; exact qb y)
    have c : 1 - χ y ≤ (U \ K).indicator (fun _ => (1:ℝ)) y := by
      by_cases hk : y ∈ K
      · simp [hk,c1 y hk]
      · rw [indicator_of_mem (show y ∈ U \ K from ⟨hy,hk⟩)]
        linarith [(cb y).1]
    have d : ⟪X y,ν y⟫ = χ y * ⟪q y,ν y⟫ := real_inner_smul_left _ _ _
    simp only [fy]
    rw [d]
    nlinarith [(abs_le.mp b).2,(cb y).2]
  have k1 : (∫ y in U, (U \ K).indicator (fun _ => (1:ℝ)) y ∂μ) ≤ ε := by
    rw [setIntegral_indicator (hU.measurableSet.diff kc.measurableSet),setIntegral_const,
      smul_eq_mul,mul_one,inter_eq_self_of_subset_right diff_subset]
    exact ((ENNReal.lt_ofReal_iff_toReal_lt
      (ne_top_of_le_ne_top fin (measure_mono diff_subset))).mp ke).le
  have g1 : (∫ y in U, ‖f y-g y‖ ∂μ) ≤ ε :=
    (setIntegral_le_integral gi (Eventually.of_forall fun _ => norm_nonneg _)).trans ge
  have i1 := integral_sub oi xi
  have i2 := integral_add ki (gu.add di)
  have i3 := integral_add gu di
  simp only [Pi.add_apply] at i2
  rw [i1,i2,i3,integral_const_mul,setIntegral_const,setIntegral_const,smul_eq_mul,
    smul_eq_mul,mul_one] at cmp
  have key : M ≤ (∫ y, ⟪X y,ν y⟫ ∂μ) + η := by
    rw [flux]
    change M - _ ≤ _ + (2*_ + M*(2*δ)) at cmp
    have : ε = η/6 := rfl
    nlinarith
  rw [← ENNReal.ofReal_toReal fin,← ENNReal.ofReal_coe_nnreal]
  refine (ENNReal.ofReal_le_ofReal key).trans (ENNReal.ofReal_add_le.trans ?_)
  gcongr
  rw [← h.gaussGreen X xc xk (adm.2.2.1.trans sub)]
  exact le_iSup₂_of_le X adm le_rfl

/-- The representing measure is the supremum perimeter on open sets. -/
theorem supPerimeter_eq [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure]
    (h : Represents dx A F μ ν) (hU : IsOpen U) (sub : U ⊆ A) (fin : μ U ≠ ⊤) :
    supPerimeter dx F U = μ U :=
  le_antisymm (supPerimeter_le h sub fin) (le_supPerimeter h hU sub fin)

/-- Fields vanishing outside `K`. -/
def fieldsIn (K : Set E) : Submodule ℝ (fields E) where
  carrier := {X | ∀ y ∉ K, X.val y = 0}
  add_mem' := fun h k y hy => by simp [h y hy,k y hy]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c X h y hy => by simp [h y hy]

set_option maxHeartbeats 1000000 in
/-- Riesz representation: the measure and the normal are constructed, not assumed. -/
theorem represents_of_sup [dx.IsAddHaarMeasure] (hF : MeasurableSet F)
    {K : Set E} (hk : IsCompact K) (fin : supPerimeter dx F K ≠ ⊤) (sub : A ⊆ K) :
    ∃ (μ : Measure E) (ν : E → E), IsFiniteMeasure μ ∧ Represents dx A F μ ν := by
  let C := (supPerimeter dx F K).toReal
  let T : fieldsIn K →ₗ[ℝ] ℝ := (div_fun dx F).comp (fieldsIn K).subtype
  let i : fieldsIn K →ₗ[ℝ] C(↥K,E) := (restrict_field K).comp (fieldsIn K).subtype
  have supp (v : fieldsIn K) : tsupport v.val.val ⊆ K :=
    closure_minimal (fun y hy => by by_contra hn; exact hy (v.property y hn)) hk.isClosed
  have unit (v : fieldsIn K) (hv : ∀ y, ‖v.val.val y‖ ≤ 1) : T v ≤ C := by
    have adm : Admissible K v.val.val :=
      ⟨(field_spec v.val).1,(field_spec v.val).2,supp v,hv⟩
    exact (ENNReal.ofReal_le_iff_le_toReal fin).mp
      (le_iSup₂ (f := fun (X : E → E) (_ : Admissible K X) =>
        ENNReal.ofReal (∫ y in F, LinearMap.trace ℝ E (fderiv ℝ X y).toLinearMap ∂dx))
        v.val.val adm)
  have bd (v : fieldsIn K) (b : ℝ) (hb : 0 ≤ b)
      (hx : ∀ x, ‖i v x‖ ≤ b) : T v ≤ C*b := by
    have all (y : E) : ‖v.val.val y‖ ≤ b := by
      by_cases hy : y ∈ K
      · exact hx ⟨y,hy⟩
      · rw [v.property y hy,norm_zero]; exact hb
    rcases hb.eq_or_lt with rfl | hp
    · have : v = 0 := Subtype.ext (Subtype.ext (funext fun y =>
        norm_le_zero_iff.mp (all y)))
      rw [this,map_zero,mul_zero]
    have := unit (b⁻¹ • v) (fun y => by
      change ‖b⁻¹ • v.val.val y‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
      exact all y)
    rwa [map_smul,smul_eq_mul,inv_mul_le_iff₀ hp,mul_comm] at this
  obtain ⟨ρ,ζ,hρ,p,_,_,q⟩ := local_polar (V := fieldsIn K) hk i T
    ENNReal.toReal_nonneg bd
  refine ⟨ρ,ζ,hρ,p,hF,?_⟩
  intro X hc hs hA
  exact q ⟨⟨X,hc,hs⟩,fun y hy => by
    by_contra hn
    exact hy (sub (hA (subset_tsupport _ hn)))⟩ X (fun _ => rfl)

/-- `(Λ,r₀)`-minimality written only with the supremum perimeter. No representing
measure or normal occurs. Competitors of infinite perimeter are harmless. -/
structure SupMinimizer (dx : Measure E) (A F : Set E) (Λ r₀ : ℝ) : Prop where
  measurableSet : MeasurableSet F
  openA : IsOpen A
  locFinite : LocFinitePerimeter dx A F
  hΛ : 0 ≤ Λ
  hr : 0 < r₀
  small : Λ*r₀ ≤ 1
  normalized : ∀ x ∈ A, x ∈ frontier F ↔
    ∀ r : ℝ, 0 < r → closedBall x r ⊆ A → supPerimeter dx F (ball x r) ≠ 0
  compare : ∀ x : E, ∀ r : ℝ, 0 < r → r < r₀ → closedBall x r ⊆ A →
    ∀ G : Set E, MeasurableSet G → closure (F ∆ G) ⊆ ball x r →
      supPerimeter dx F (ball x r) ≤
        supPerimeter dx G (ball x r) + ENNReal.ofReal Λ * dx (F ∆ G)

variable {Λ r₀ : ℝ} [dx.IsAddHaarMeasure]

/-- On relatively compact open subsets the two formulations of minimality agree in the
direction needed for the regularity theorem. -/
theorem SupMinimizer.toMinimizer (h : SupMinimizer dx A F Λ r₀) {A' : Set E}
    (ho : IsOpen A') (hk : IsCompact (closure A')) (hs : closure A' ⊆ A) :
    ∃ (μ : Measure E) (ν : E → E), IsFiniteMeasure μ ∧ Minimizer dx A' F μ ν Λ r₀ ∧
      ∀ U, IsOpen U → U ⊆ A' → μ U = supPerimeter dx F U := by
  obtain ⟨μ,ν,hμ,rep⟩ := represents_of_sup h.measurableSet hk (h.locFinite _ hk hs)
    subset_closure
  have inA : A' ⊆ A := subset_closure.trans hs
  have eq (U : Set E) (hU : IsOpen U) (hu : U ⊆ A') : μ U = supPerimeter dx F U :=
    (supPerimeter_eq rep hU hu (measure_ne_top _ _)).symm
  refine ⟨μ,ν,hμ,⟨rep,ho,h.hΛ,h.hr,h.small,?_,?_⟩,eq⟩
  · intro x hx
    rw [h.normalized x (inA hx)]
    constructor
    · intro hn r hr hz
      obtain ⟨s,hs0,hsA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
      have hm : 0 < min r s := lt_min hr hs0
      have ha : closedBall x (min r s) ⊆ A' :=
        (closedBall_subset_closedBall (min_le_right _ _)).trans hsA
      apply hn _ hm (ha.trans inA)
      rw [← eq _ isOpen_ball (ball_subset_closedBall.trans ha)]
      exact measure_mono_null (ball_subset_ball (min_le_left _ _)) hz
    · intro hn r hr _ hz
      obtain ⟨s,hs0,hsA⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
      have hm : 0 < min r s := lt_min hr hs0
      apply hn _ hm
      rw [eq _ isOpen_ball (ball_subset_closedBall.trans
        ((closedBall_subset_closedBall (min_le_right _ _)).trans hsA))]
      exact le_zero_iff.mp ((supPerimeter_mono (ball_subset_ball (min_le_left _ _))).trans hz.le)
  intro x r hr hr' ha G σ η hσ rG inc
  have hb : ball x r ⊆ A' := ball_subset_closedBall.trans ha
  rw [eq _ isOpen_ball hb,← supPerimeter_eq rG isOpen_ball hb measure_ball_lt_top.ne]
  exact h.compare x r hr hr' (ha.trans inA) G rG.measurableSet inc

/-- Maggi 21.8 from the variation-supremum definition, on every open `A' ⋐ A`.
The measure in the conclusion is produced by the theorem and is the perimeter. -/
theorem theorem21_8_sup {m : ℕ} (h : SupMinimizer dx A F Λ r₀)
    (dim : Module.finrank ℝ E = m+1) (hm : 0 < m) {A' : Set E}
    (ho : IsOpen A') (hk : IsCompact (closure A')) (hs : closure A' ⊆ A) :
    ∃ (μ : Measure E) (ν : E → E), IsFiniteMeasure μ ∧ Represents dx A' F μ ν ∧
    (∀ U, IsOpen U → U ⊆ A' → μ U = supPerimeter dx F U) ∧
    (A' ∩ reducedBoundary μ ν ⊆ A' ∩ frontier F) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1/2 → ∀ x : ↥(A' ∩ frontier F),
      x.val ∈ reducedBoundary μ ν →
        AdaptedGraph x (normal μ ν x.val) γ (EuclideanSpace ℝ (Fin m))) ∧
    IsOpen {x : ↥(A' ∩ frontier F) | x.val ∈ reducedBoundary μ ν} ∧
    μH[(m:ℝ)] ((A' ∩ frontier F) \ reducedBoundary μ ν) = 0 := by
  obtain ⟨μ,ν,hμ,q,eq⟩ := h.toMinimizer ho hk hs
  exact ⟨μ,ν,hμ,q.toRepresents,eq,theorem21_8 q dim hm⟩

/-- Non-vacuity: every half-space satisfies all hypotheses of `theorem21_8`,
with a nonempty boundary. -/
theorem halfspace_minimizer [Nontrivial E] {m : ℕ} (dim : Module.finrank ℝ E = m+1)
    (z : E) {v : E} (hv : ‖v‖ = 1) :
    ∃ σ : Measure E, IsLocallyFiniteMeasure σ ∧
      Minimizer dx univ (below z v) σ (fun _ => v) 0 1 ∧ z ∈ frontier (below z v) := by
  let pl := planes_of_haar dx univ dim
  obtain ⟨σ,hσ,rep,_⟩ := pl.flat z v hv
  have pos_ball (x : E) (hx : ⟪v,x-z⟫ = 0) (r : ℝ) (hr : 0 < r) : σ (ball x r) ≠ 0 := by
    obtain ⟨τ,hτ,rt,mt⟩ := pl.flat x v hv
    have same : below x v = below z v := by
      ext y
      have : ⟪v,y-z⟫ = ⟪v,y-x⟫ := by
        rw [← sub_add_sub_cancel y x z,inner_add_right,hx,add_zero]
      simp only [below,mem_setOf_eq,this]
    rw [same] at rt
    rw [← supPerimeter_eq rep isOpen_ball (subset_univ _) measure_ball_lt_top.ne,
      supPerimeter_eq rt isOpen_ball (subset_univ _) measure_ball_lt_top.ne]
    intro hz
    have hm := mt (r/2) (half_pos hr)
    have h0 : τ (closedBall x (r/2)) = 0 :=
      measure_mono_null (closedBall_subset_ball (half_lt_self hr)) hz
    rw [mass,Measure.restrict_eq_zero.mpr h0,integral_zero_measure,mul_zero] at hm
    exact (pow_pos (half_pos hr) m).ne hm
  have off (x : E) (hx : x ∉ frontier (below z v)) : ∃ r : ℝ, 0 < r ∧ σ (ball x r) = 0 := by
    have cases : below z v ∈ 𝓝 x ∨ (below z v)ᶜ ∈ 𝓝 x := by
      by_contra! hn
      apply hx
      rw [frontier_eq_closure_inter_closure]
      constructor
      · rw [← compl_compl (below z v),closure_compl]
        exact fun h => hn.2 (mem_interior_iff_mem_nhds.mp h)
      · rw [closure_compl]
        exact fun h => hn.1 (mem_interior_iff_mem_nhds.mp h)
    have main (r : ℝ) (hc : ball x r ⊆ below z v ∨ ball x r ⊆ (below z v)ᶜ) :
        σ (ball x r) = 0 := by
      rw [← supPerimeter_eq rep isOpen_ball (subset_univ _) measure_ball_lt_top.ne]
      refine le_zero_iff.mp (iSup₂_le fun X hX => ?_)
      have van (y : E) (hy : y ∉ ball x r) : divergence X y = 0 := by
        by_contra hn
        exact hy (hX.2.2.1 (div_supp (subset_tsupport _ hn)))
      have : (∫ y in below z v, divergence X y ∂dx) = 0 := by
        rcases hc with hc | hc
        · rw [setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun y hy => van y (fun h => hy (hc h)))]
          exact div_zero dx hX.1 hX.2.1
        · exact setIntegral_eq_zero_of_forall_eq_zero (fun y hy => van y (fun h => hc h hy))
      change ENNReal.ofReal (∫ y in below z v, divergence X y ∂dx) ≤ 0
      rw [this,ENNReal.ofReal_zero]
    rcases cases with h | h
    · obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
      exact ⟨r,hr,main r (.inl hs)⟩
    · obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
      exact ⟨r,hr,main r (.inr hs)⟩
  have norm_iff (x : E) :
      x ∈ frontier (below z v) ↔ ∀ r : ℝ, 0 < r → σ (ball x r) ≠ 0 := by
    constructor
    · intro hx
      have hc : Continuous fun y : E => ⟪v,y-z⟫ := by fun_prop
      exact pos_ball x (frontier_le_subset_eq hc continuous_const hx)
    · intro h
      by_contra hn
      obtain ⟨r,hr,h0⟩ := off x hn
      exact h r hr h0
  refine ⟨σ,hσ,⟨rep,isOpen_univ,le_rfl,one_pos,by norm_num,fun x _ => norm_iff x,?_⟩,
    (norm_iff z).mpr (pos_ball z (by simp))⟩
  intro x r hr _ ha G ρ η hρ rG inc
  have := calibrate rep hv rG hr ha inc
  rw [ENNReal.ofReal_zero,zero_mul,add_zero]
  exact (ENNReal.toReal_le_toReal measure_ball_lt_top.ne measure_ball_lt_top.ne).mp this

end Maggi.Water
