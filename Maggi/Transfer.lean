import Maggi.Balance

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [MeasurableSpace E] {μ : Measure E} {x z v : E}
  {r α M Λ e τ δ γ : ℝ} {m : ℕ}
  {ν : E → E} {A F : Set E} {dx : Measure E} {r₀ : ℝ}

/-- The scale-invariant upper mass and radial estimates are required on
small interior balls only. Sharp mass comparison is required only in thin slabs. -/
structure Estimates (μ : Measure E) (ν : E → E) (A F : Set E) (Λ : ℝ) (m : ℕ) where
  c : ℝ
  M : ℝ
  hc : 0 < c
  hM : 0 < M
  localBall : ∀ x ∈ A ∩ frontier F, ∃ U ∈ 𝓝 x, ∃ R : ℝ, 0 < R ∧
    (∀ y ∈ U ∩ (A ∩ frontier F), ∀ r : ℝ, 0 < r → r ≤ R →
      closedBall y r ⊆ A ∧ (c/r^m)*μ.real (closedBall y r) ≤ M ∧
      Balance μ ν m y r (c/r^m) Λ M) ∧
    (∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ U ∩ (A ∩ frontier F), ∀ r e : ℝ, 0 < r → r ≤ R → 0 < e → e ≤ ε →
      Λ*r ≤ e → ∀ v, Slab F y r e v →
      ∀ z ∈ frontier F, dist z y ≤ r/4 → (c/r^m)*mass μ y r (pos y r z) ≤ 1+τ)

variable [BorelSpace E] [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ]

theorem support (h : Minimizer dx A F μ ν Λ r₀) (ha : closedBall x r ⊆ A) :
    ∀ᵐ y ∂μ.restrict (closedBall x r), y ∈ frontier F := by
  apply (ae_restrict_iff' measurableSet_closedBall).mpr
  have hh : ∀ᵐ y ∂μ, y ∈ reduced (avg μ ν) := ae_iff.mpr h.toPolar.concentrated
  filter_upwards [hh] with y hy using fun hb => h.boundary (ha hb) hy

set_option maxHeartbeats 800000 in
theorem Balance.means (bal : Balance μ ν m x r α Λ M)
    (h : Minimizer dx A F μ ν Λ r₀) (ha : closedBall x r ⊆ A)
    (hr : 0 < r) (he : 0 < e) (sl : Slab F x r e v)
    (err : M*Λ*r*(1+e⁻¹) ≤ τ)
    (upper : ∀ z ∈ frontier F, dist z x ≤ r/4 → α * mass μ x r (pos x r z) ≤ 1+τ) :
    Means μ F x r e v α τ := by
  have hs := support h ha
  have heightBound : ∀ᵐ y ∂μ.restrict (closedBall x r), |height x r e v y| ≤ 1 := by
    filter_upwards [hs,ae_restrict_mem measurableSet_closedBall] with y hy hb
    exact sl.height_le hr he hy hb
  have hf : Continuous (height x r e v) := by unfold height pos; fun_prop
  have eq (y : E) : height x r e v y = ⟪e⁻¹ • v,pos x r y⟫ := by
    rw [height,real_inner_smul_left,div_eq_inv_mul]
  have hi (z : E) : IntegrableOn (fun y => weight (pos x r z) (pos x r y)) (closedBall x r) μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by unfold weight pos; fun_prop)
  have hj (z : E) : IntegrableOn (fun y => height x r e v y * weight (pos x r z) (pos x r y))
      (closedBall x r) μ :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by unfold weight pos; fun_prop)
  have supp (z : E) (hz : z ∈ frontier F) (hd : dist z x ≤ r/4) :=
    (h.normalized z (ha (mem_closedBall.mpr (by linarith : dist z x ≤ r)))).mp hz
  refine ⟨upper,?_,?_⟩
  · intro z hz hd
    have hh := bal.mean (supp z hz hd) (by linarith)
      (f := fun y => 1+height x r e v y) (b := e⁻¹ • v) (continuous_const.add hf)
      (fun y => by dsimp only; rw [eq]) (by
        filter_upwards [heightBound] with y hy
        rw [abs_le] at hy
        exact ⟨by linarith,by linarith⟩)
    simp only [add_mul,one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),
      sl.unit,mul_one,integral_add (hi z) (hj z)] at hh
    exact hh.trans (add_le_add le_rfl err)
  intro z hz hd
  have hh := bal.mean (supp z hz hd) (by linarith)
    (f := fun y => 1-height x r e v y) (b := -(e⁻¹ • v)) (continuous_const.sub hf)
    (fun y => by dsimp only; rw [eq,inner_neg_left,sub_eq_add_neg]) (by
      filter_upwards [heightBound] with y hy
      rw [abs_le] at hy
      exact ⟨by linarith,by linarith⟩)
  simp only [sub_mul,one_mul,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),
    sl.unit,mul_one,integral_sub (hi z) (hj z)] at hh
  exact hh.trans (add_le_add le_rfl err)

namespace Estimates
variable (d : Estimates μ ν A F Λ m)

theorem density (h : Minimizer dx A F μ ν Λ r₀)
    (hx : x ∈ A ∩ frontier F) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r^m ≤ 2*d.c * μ.real (closedBall x r) := by
  obtain ⟨U,hU,R,hR,all,_⟩ := d.localBall x hx
  have ht : Tendsto (fun r : ℝ => d.M*Λ*r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.const_mul (d.M*Λ) : Tendsto _ (𝓝 (0:ℝ)) _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR),
    mem_nhdsWithin_of_mem_nhds (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))]
    with r hr hrR herr
  have hp := mem_Ioi.mp hr
  have hb := (all x ⟨mem_of_mem_nhds hU,hx⟩ r hp (mem_Iio.mp hrR).le).2.2
  have hl := hb.lower ((h.normalized x hx.1).mp hx.2) hp
  rw [div_mul_eq_mul_div] at hl
  have he : 1/2 ≤ d.c*μ.real (closedBall x r)/r^m := by linarith
  linarith [(le_div_iff₀ (pow_pos hp m)).mp he]

include d in
theorem singular [μ.OuterRegular] (h : Minimizer dx A F μ ν Λ r₀) :
    μH[(m:ℝ)] ((A ∩ frontier F) \ reducedBoundary μ ν) = 0 := by
  rw [h.toPolar.reduced_eq]
  exact h.toPolar.singular (mul_nonneg (by norm_num) d.hc.le) (fun _ hx => d.density h hx)

private theorem error_control (hM : 0 < M) (hΛ : 0 ≤ Λ) (hr : 0 < r)
    (he : 0 < e) (he' : e ≤ 1) (hf : Λ*r ≤ δ*e)
    (hd : δ ≤ τ/(2*M)) : M*Λ*r*(1+e⁻¹) ≤ τ := by
  have h₁ : M*Λ*r ≤ M*δ*e := by linarith [mul_le_mul_of_nonneg_left hf hM.le]
  have h₂ : M*Λ*r/e ≤ M*δ := (div_le_iff₀ he).mpr h₁
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left
    ((mul_nonneg hΛ hr.le).trans hf) he
  rw [mul_add,mul_one,← div_eq_mul_inv]
  linarith only [h₁,h₂,mul_le_of_le_one_right (mul_nonneg hM.le hδ) he',
    (le_div_iff₀ (by positivity : 0 < 2*M)).mp hd]

include d in
set_option maxHeartbeats 800000 in
theorem step (h : Minimizer dx A F μ ν Λ r₀) (hx : x ∈ A ∩ frontier F)
    (hg : 0 < γ) (hg1 : γ < 1/2) :
    ∃ U ∈ 𝓝 x, Nonempty (Step F (U ∩ (A ∩ frontier F)) Λ γ) := by
  obtain ⟨U,hU,R,hR,all,sharp⟩ := d.localBall x hx
  have hM := d.hM
  obtain ⟨a,⟨ha,ha1,hscale⟩,ha'⟩ := ((choose_scale (20*d.M) hg1).and
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1/4 from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  let q := a^γ
  have hq : 0 < q := Real.rpow_pos_of_pos ha γ
  have hq1 : q < 1 := Real.rpow_lt_one ha.le ha1 hg
  have hs : 40*d.M*a ≤ q := by
    change 2*(20*d.M)*a ≤ q^2 at hscale
    nlinarith
  let τ := q*a/16
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨e₀,he₀,hu⟩ := sharp τ hτ
  let δ := min 1 (τ/(2*d.M))
  let ε := min e₀ (min (a/2) ((1/2)/d.M))
  have hd : 0 < δ := by unfold δ; positivity
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨U,hU,⟨⟨a,δ,ε,R,ha,ha1,hd,he,hR,?_⟩⟩⟩
  intro y hy r e hr hrR he hε hf v sl
  obtain ⟨hA,hB,bal⟩ := all y hy r hr hrR
  have hea : e < a := (hε.trans ((min_le_right _ _).trans
    (min_le_left _ _))).trans_lt (half_lt_self ha)
  have hem : e*d.M ≤ 1/2 := (le_div_iff₀ hM).mp
    (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have err := error_control hM h.hΛ hr he (hea.le.trans ha1.le) hf (min_le_right _ _)
  have hu' := hu y hy r e hr hrR he (hε.trans (min_le_left _ _))
    (hf.trans (mul_le_of_le_one_left he.le (min_le_left _ _))) v sl
  exact improve sl hy.2.2 hr he ha ha'.le hq hq1 hea hem hs (support h hA)
    bal.posα.le hB (bal.means h hA hr he sl err hu')

end Estimates
end Maggi.Water
