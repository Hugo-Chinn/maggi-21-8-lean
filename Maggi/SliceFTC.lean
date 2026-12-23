import Maggi.SliceFrame

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {dx : Measure E} [dx.IsAddHaarMeasure]
  {m : ℕ} {v z : E} {A : Set E}

variable {f : Base m × ℝ → ℝ}

private theorem dx_int (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (u : Base m × ℝ) :
    Integrable (fun p => fderiv ℝ f p u) (productVol m) := by
  have h := hc.continuous_fderiv le_rfl
  exact (by fun_prop : Continuous (fun p => fderiv ℝ f p u)).integrable_of_hasCompactSupport
    ((hs.fderiv ℝ).comp_left (g := fun l : Base m × ℝ →L[ℝ] ℝ => l u) rfl)

private theorem horizontal_zero (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (q : Base m) (t : ℝ) :
    ∫ y : Base m, fderiv ℝ f (y,t) (q,0) = 0 := by
  let g := fun y : Base m => f (y,t)
  have hg : ContDiff ℝ 1 g := hc.comp (contDiff_id.prodMk contDiff_const)
  have cs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (hs.isCompact.image continuous_fst) (fun y hy => ⟨(y,t),subset_tsupport f hy,rfl⟩)
  have hh := hg.continuous_fderiv le_rfl
  have hi : Integrable (fun y => fderiv ℝ g y q) :=
    (by fun_prop : Continuous (fun y => fderiv ℝ g y q)).integrable_of_hasCompactSupport
      ((cs.fderiv ℝ).comp_left (g := fun l : Base m →L[ℝ] ℝ => l q) rfl)
  have eq (y : Base m) : fderiv ℝ f (y,t) (q,0) = fderiv ℝ g y q := by
    have hy := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y (𝕜 := ℝ))
    exact (congrArg (fun l : Base m →L[ℝ] ℝ => l q)
      (((hc.differentiable le_rfl _).hasFDerivAt.comp y hy).fderiv)).symm
  simp_rw [eq]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1:ℝ)) (g := g) (v := q) (by simp) (by simpa using hi)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport (μ := volume) cs)
    (differentiable_const _) (hg.differentiable le_rfl)
  simpa using h

private theorem vertical_flux (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (q : Base m) :
    (∫ t in Iic (0:ℝ), fderiv ℝ f (q,t) (0,1)) = f (q,0) := by
  let g := fun t : ℝ => f (q,t)
  have hd := hc.continuous_fderiv le_rfl
  have hi : Integrable (fun t => fderiv ℝ f (q,t) (0,1)) :=
    (by fun_prop : Continuous (fun t => fderiv ℝ f (q,t) (0,1))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((hs.fderiv ℝ).isCompact.image continuous_snd)
        (fun t ht => ⟨(q,t),subset_tsupport _ (fun h => ht (by simp [h])),rfl⟩))
  have lim : Tendsto g atBot (𝓝 0) := by
    obtain ⟨b,hb⟩ := (hs.isCompact.image continuous_snd).bddBelow
    apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [eventually_lt_atBot b] with t ht
    exact Eq.symm (by by_contra hn; exact (not_le.mpr ht) (hb ⟨(q,t),subset_tsupport _ hn,rfl⟩))
  have h (t : ℝ) (_ : t ∈ Iic (0:ℝ)) : HasDerivAt g (fderiv ℝ f (q,t) (0,1)) t :=
    ((hc.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t q).prodMk (hasDerivAt_id' t)))
  simpa [g] using integral_Iic_of_hasDerivAt_of_tendsto' h hi.integrableOn lim

theorem product_flux (hc : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (u : Base m × ℝ) :
    (∫ p in univ ×ˢ Iic 0, fderiv ℝ f p u ∂productVol m) =
      u.2 * ∫ y : Base m, f (y,0) := by
  let ρ := (volume : Measure (Base m)).prod ((volume : Measure ℝ).restrict (Iic 0))
  have eq : (productVol m).restrict (univ ×ˢ Iic 0) = ρ := by
    rw [productVol,← Measure.prod_restrict,Measure.restrict_univ]
  have hi (w : Base m × ℝ) : Integrable (fun p => fderiv ℝ f p w) ρ :=
    eq ▸ (dx_int hc hs w).integrableOn (s := univ ×ˢ Iic 0)
  have decomp (p : Base m × ℝ) :
      fderiv ℝ f p u = fderiv ℝ f p (u.1,0) + u.2 * fderiv ℝ f p (0,1) := by
    rw [← smul_eq_mul,← map_smul,← map_add]
    simp
  simp_rw [decomp]
  rw [eq,integral_add (hi _) ((hi _).const_mul _),integral_const_mul,
    integral_prod_symm _ (hi (u.1,0)),integral_prod _ (hi (0,1))]
  simp [horizontal_zero hc hs, vertical_flux hc hs]

end Maggi.Water
