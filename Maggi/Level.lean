import Maggi.MollLip
open Set MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal CompactlySupported
noncomputable section
namespace Maggi.Water


open Real

theorem transition_mono : Monotone smoothTransition := by
  have m : Monotone expNegInvGlue := by
    intro a b h
    by_cases ha : a ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos ha]; exact expNegInvGlue.nonneg _
    have hb := lt_of_lt_of_le (not_le.mp ha) h
    simp [expNegInvGlue,ha,not_le.mpr hb,one_div,one_div_le_one_div_of_le (not_le.mp ha) h,
      inv_anti₀ (not_le.mp ha) h]
  intro a b h
  rw [smoothTransition,smoothTransition,div_le_div_iff₀
    (smoothTransition.pos_denom a) (smoothTransition.pos_denom b)]
  have q := mul_le_mul (m h) (m (sub_le_sub_left h 1)) (expNegInvGlue.nonneg _)
    (expNegInvGlue.nonneg b)
  linarith

theorem transition_pos (x : ℝ) : 0 ≤ deriv smoothTransition x := by
  have hh := hasDerivAt_iff_tendsto_slope.mp
    ((smoothTransition.contDiff (n := 1)).differentiable le_rfl x).hasDerivAt
  apply ge_of_tendsto hh
  filter_upwards with y
  rw [slope_def_field]
  rcases le_total x y with h|h
  · exact div_nonneg (sub_nonneg.mpr (transition_mono h)) (sub_nonneg.mpr h)
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (transition_mono h)) (sub_nonpos.mpr h)

def stepVal (d u t : ℝ) := smoothTransition ((u-t)/d)
def stepRate (d u t : ℝ) := deriv smoothTransition ((u-t)/d) / d

theorem rate_positive {d : ℝ} (hd : 0 < d) (u t : ℝ) :
    0 ≤ stepRate d u t := div_nonneg (transition_pos _) hd.le

theorem rate_integral {d : ℝ} (_hd : 0 < d) (u : ℝ) :
    (∫ t in Ioc (0:ℝ) 1, stepRate d u t) ≤ 1 := by
  have h (t : ℝ) : HasDerivAt (fun s => -stepVal d u s) (stepRate d u t) t := by
    have hx := ((hasDerivAt_id' t).const_sub u).div_const d
    have hy := ((smoothTransition.contDiff (n := 1)).differentiable le_rfl ((u-t)/d)).hasDerivAt
    convert (hy.comp t hx).neg using 1
    simp [stepRate,div_eq_mul_inv]
  have hc : Continuous (stepRate d u) := by
    exact (((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
      ((continuous_const.sub continuous_id').div_const d)).div_const d
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable _ _)]
  unfold stepVal
  linarith [smoothTransition.le_one ((u-0)/d),smoothTransition.nonneg ((u-1)/d)]


def levels : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
instance : IsProbabilityMeasure levels := by
  constructor; simp [levels]

theorem size_levels {u : ℝ} (hu : u ≤ 1) :
    levels.real (Ioc 0 u) = max u 0 := by
  rw [levels,measureReal_restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left
    (Ioc_subset_Ioc le_rfl hu),measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal']
  
theorem value_integral {d u v a : ℝ} (hd : 0 < d) (hv : v ∈ Icc (0:ℝ) 1)
    (hu : u ≤ v) (ha : a + d ≤ u) :
    a ≤ (∫ t, stepVal d u t ∂levels) ∧ (∫ t, stepVal d u t ∂levels) ≤ v := by
  have hi : Integrable (stepVal d u) levels := by
    have hc : Continuous (stepVal d u) :=
      smoothTransition.continuous.comp ((continuous_const.sub continuous_id').div_const _)
    exact Integrable.mono' (integrable_const 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs,stepVal,abs_of_nonneg (smoothTransition.nonneg _)]
        exact smoothTransition.le_one _)
  have eq (s : ℝ) (hs : s ≤ 1) :
      (∫ t, (Ioc (0:ℝ) s).indicator (fun _ => (1:ℝ)) t ∂levels) = max s 0 := by
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,size_levels hs,smul_eq_mul,mul_one]
  constructor
  · refine (le_max_left a 0).trans ?_
    rw [← eq a (by linarith [hv.2])]
    refine integral_mono ((integrable_const _).indicator measurableSet_Ioc) hi ?_
    intro t
    by_cases ht : t ∈ Ioc 0 a
    · rw [indicator_of_mem ht,stepVal,smoothTransition.one_of_one_le
        ((le_div_iff₀ hd).mpr (by linarith [ht.2]))]
    rw [indicator_of_not_mem ht]; exact smoothTransition.nonneg _
  refine le_trans ?_ ((eq v hv.2).trans (max_eq_left hv.1)).le
  refine integral_mono_ae hi ((integrable_const _).indicator measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := 0) (b := 1))] with t ht
  by_cases h : t ∈ Ioc 0 v
  · rw [indicator_of_mem h]; exact smoothTransition.le_one _
  have q : v < t := lt_of_not_ge (fun hh => h ⟨ht.1,hh⟩)
  rw [indicator_of_not_mem h,stepVal,smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]

end Maggi.Water
