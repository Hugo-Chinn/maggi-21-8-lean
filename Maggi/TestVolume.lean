import Maggi.Reynolds
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Motion
variable {X : E → E} {f : E → ℝ} {t : ℝ}

include X in
theorem sample_cont (hc : ContDiff ℝ 1 X) (cp : ContDiff ℝ 1 f) (s : ℝ) :
    Continuous (sample X f s) := by
  have hx := hc.continuous
  have hf := cp.continuous
  have hh := hc.continuous_fderiv le_rfl
  exact (det_smooth.continuous.comp (show Continuous (J X s) by unfold J strain; fun_prop)).mul
    (hf.comp (by unfold flow; fun_prop))

theorem rate_cont (a : Motion X t) (cp : ContDiff ℝ 1 f) (y : E) :
    ContinuousAt (Function.uncurry (rateAt X f)) (t,y) := by
  have hx := a.smooth.continuous
  have hh := a.smooth.continuous_fderiv le_rfl
  have hf := cp.continuous
  have hd := cp.continuous_fderiv le_rfl
  have cj : Continuous (Function.uncurry (J X)) := by
    unfold Function.uncurry J strain; fun_prop
  have cd := det_smooth.continuous.comp cj
  have ci : ContinuousAt (Ring.inverse : EndR E → EndR E) (Function.uncurry (J X) (t,y)) :=
    (contDiffAt_ringInverse ℝ (n := 1) (a.unit y).unit).continuousAt
  have cv : ContinuousAt (fun p : ℝ × E => Ring.inverse (J X p.1 p.2)) (t,y) :=
    ci.comp (cj.continuousAt (x := (t,y)))
  have cg : Continuous (fun p : ℝ × E => flow X p.1 p.2) := by unfold flow; fun_prop
  exact cd.continuousAt.neg.mul (((hf.comp cg).continuousAt.mul
    (traceOp.continuous.continuousAt.comp ((hh.comp continuous_snd).continuousAt.mul cv))).add
      ((hd.comp cg).clm_apply (hx.comp continuous_snd)).continuousAt)

variable [MeasurableSpace E] [BorelSpace E] {dx μ : Measure E}
  [dx.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
  {A F : Set E} {ν : E → E} {x : E} {r : ℝ}

def testVol (dx : Measure E) (F : Set E) (X : E → E) (f : E → ℝ) (t : ℝ) :=
  ∫ y in flow X t '' F, f y ∂dx

theorem test_deriv (h : Represents dx A F μ ν) (ho : IsOpen A)
    (hs : tsupport X ⊆ ball x r) (ha : closedBall x r ⊆ A)
    (cp : ContDiff ℝ 1 f) (cs : Function.support f ⊆ ball x r)
    (hm : ∀ᶠ s in 𝓝 t, Nonempty (Motion X s)) :
    HasDerivAt (testVol dx F X f)
      (-(∫ y, ⟪f (flow X t y) • X y,cof (fderiv ℝ X y) t (ν y)⟫ ∂μ)) t := by
  let K := closedBall x r
  have hk := isCompact_closedBall x r
  obtain ⟨d,hd,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hm
  obtain ⟨a⟩ := hm.self_of_nhds
  have hc : ContinuousOn (Function.uncurry (rateAt X f)) (closedBall t d ×ˢ K) := by
    rintro ⟨s,y⟩ hy
    obtain ⟨b⟩ : Nonempty (Motion X s) := inc hy.1
    exact (rate_cont b cp y).continuousWithinAt
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t d).prod hk).exists_bound_of_continuousOn hc
  have dc : Continuous (rateAt X f t) := continuous_iff_continuousAt.mpr fun y =>
    (rate_cont a cp y).comp (show ContinuousAt (fun z => (t,z)) y by fun_prop)
  have rate : HasDerivAt (fun s => ∫ y in K, sample X f s y ∂dx.restrict F)
      (∫ y in K, rateAt X f t y ∂dx.restrict F) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := sample X f)
      (F' := rateAt X f) (bound := fun _ => C) hd
      (Eventually.of_forall fun s => (sample_cont a.smooth cp s).aestronglyMeasurable)
      ((sample_cont a.smooth cp t).continuousOn.integrableOn_compact hk)
      dc.aestronglyMeasurable ?_ (integrableOn_const.mpr (.inr hk.measure_lt_top)) ?_).2
    · filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
      exact fun s hst => hC (s,y) ⟨ball_subset_closedBall hst,hy⟩
    apply Eventually.of_forall
    intro y s hst
    obtain ⟨b⟩ : Nonempty (Motion X s) := inc (ball_subset_closedBall hst)
    exact b.sample_diff cp y
  have hx : HasCompactSupport X := hk.of_isClosed_subset (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
  have sy := a.speed_support f hx
  have sc : ContDiff ℝ 1 (a.speed f) := cp.smul (a.smooth.comp a.inverse_smooth)
  have hg := a.flux h ho (hs.trans (ball_subset_closedBall.trans ha)) sc
    (hx.isCompact.of_isClosed_subset (isClosed_tsupport _) sy)
    (sy.trans (hs.trans (ball_subset_closedBall.trans ha)))
  have zero (y : E) (hy : y ∉ K) : rateAt X f t y = 0 := by
    have hn : a.e y ∉ ball x r := fun hh =>
      hy (ball_subset_closedBall ((a.preimage hs).subset hh))
    have hz : divergence (a.speed f) (a.e y) = 0 := by
      by_contra he
      exact hn (hs (sy (div_supp (subset_tsupport _ he))))
    rw [a.speed_div cp, hz,mul_zero,neg_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero zero] at rate
  have eq : ∀ y, rateAt X f t y = -((J X t y).det * divergence (a.speed f) (a.e y)) :=
    a.speed_div cp
  rw [a.change dx h.measurableSet] at hg
  have id : ∀ y, a.speed f (a.e y) = f (flow X t y) • X y := by
    intro y
    rw [speed,a.e.symm_apply_apply,a.eq]
  simp_rw [id] at hg
  have hh : (∫ y in F, rateAt X f t y ∂dx) =
      -(∫ y, ⟪f (flow X t y) • X y,cof (fderiv ℝ X y) t (ν y)⟫ ∂μ) := by
    simp_rw [eq,integral_neg,hg]
  rw [← hh]
  apply rate.congr_of_eventuallyEq
  filter_upwards [hm] with s hsm
  obtain ⟨b⟩ := hsm
  rw [testVol,← b.eq,b.change dx h.measurableSet]
  have van (y : E) (hy : y ∉ K) : sample X f s y = 0 := by
    have hn : b.e y ∉ ball x r := fun hh =>
      hy (ball_subset_closedBall ((b.preimage hs).subset hh))
    have hz : f (b.e y) = 0 := by by_contra he; exact hn (cs he)
    rw [sample,← b.eq,hz,mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero van,b.eq]
  rfl

end Motion
end Maggi.Water
