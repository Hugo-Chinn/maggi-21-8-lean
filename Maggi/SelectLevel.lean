import Maggi.Level
open Set MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal CompactlySupported
noncomputable section
namespace Maggi.Water


open scoped Topology
theorem select_level (f : ℕ → ℝ → ℝ) (hi : ∀ n, Integrable (f n) levels)
    (hn : ∀ n t, 0 ≤ f n t) {u : ℕ → ℝ} {C : ℝ}
    (hu : Tendsto u atTop (𝓝 C)) (hb : ∀ n, (∫ t, f n t ∂levels) ≤ u n) :
    ∃ t : ℝ, 0 < t ∧ ∀ b, C < b → ∃ᶠ n in atTop, f n t < b := by
  classical
  let g := fun n t => ENNReal.ofReal (f n t)
  have hg (n) : AEMeasurable (g n) levels := (hi n).aemeasurable.ennreal_ofReal
  let h := fun t => liminf (fun n => g n t) atTop
  have hc : 0 ≤ C := ge_of_tendsto hu (Eventually.of_forall fun n =>
    le_trans (integral_nonneg (hn n)) (hb n))
  have le : (∫⁻ t, h t ∂levels) ≤ ENNReal.ofReal C := by
    refine (lintegral_liminf_le' hg).trans ?_
    have eq : liminf (fun n => ENNReal.ofReal (u n)) atTop = ENNReal.ofReal C :=
      (ENNReal.tendsto_ofReal hu).liminf_eq
    refine le_trans ?_ eq.le
    refine liminf_le_liminf ?_
    filter_upwards with n
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hb n))
    exact (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))).ge
  obtain ⟨t,ht,he⟩ : ∃ t, 0 < t ∧ h t ≤ ENNReal.ofReal C := by
    by_contra! H
    have gt : ∀ᵐ t ∂levels, ENNReal.ofReal C < h t := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := 0) (b := 1))] with t ht
      exact H t ht.1
    have q := lintegral_strict_mono (NeZero.ne levels) (show AEMeasurable h levels from
      (Measurable.liminf (fun n => (hg n).measurable_mk)).aemeasurable.congr
        ((ae_all_iff.mpr (fun n => (hg n).ae_eq_mk.symm)).mono fun t ht =>
          congrArg (fun z : ℕ → ℝ≥0∞ => liminf z atTop) (funext ht))) (by simp : (∫⁻ _t, ENNReal.ofReal C ∂levels) ≠ ⊤) gt
    exact (not_lt_of_ge le) (by simpa using q)
  refine ⟨t,ht,fun b hb' => ?_⟩
  have lt := he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hb')).mpr hb')
  exact (frequently_lt_of_liminf_lt (u := fun n => g n t) (by isBoundedDefault) lt).mono
    (fun n hh => (ENNReal.ofReal_lt_ofReal_iff (hc.trans_lt hb')).mp hh)
end Maggi.Water
