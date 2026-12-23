import Maggi.ChoosePatch
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ σ : Measure E}
  [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure σ] [dx.IsAddHaarMeasure]
  {K A F G H : Set E} {ν η X : E → E} {C : ℝ}


theorem const_phase (dx : Measure E) [dx.IsAddHaarMeasure] (A : Set E)
    (hh : H = ∅ ∨ H = univ) : Represents dx A H 0 (fun _ => 0) := by
  refine ⟨⟨aestronglyMeasurable_const,by simp⟩,by rcases hh with rfl|rfl <;> simp,?_⟩
  intro X hx hs _
  change (∫ y in H, divergence X y ∂dx) = _
  rcases hh with rfl|rfl <;> simp [div_zero dx hx hs]

theorem glue_of_haar (dx : Measure E) [dx.IsAddHaarMeasure] (A : Set E) : Glue dx A := by
  intro F H μ σ ν hμ hσ h ph x r _ ha φ L hl hc hb hs lip
  obtain ⟨η,p⟩ : ∃ η, Represents dx A H σ η := by
    rcases ph with q|⟨hh,rfl⟩
    · exact q
    exact ⟨_,const_phase dx A hh⟩
  let K := tsupport φ
  have hk : IsCompact K := (isCompact_closedBall x r).of_isClosed_subset
    (isClosed_tsupport _) (hs.trans ball_subset_closedBall)
  obtain ⟨t,ht,bound⟩ := choose_patch h p hk (hs.trans (ball_subset_closedBall.trans ha))
    hl hc hb (outside_lip hl hs lip)
  have mg := joint_meas h.measurableSet p.measurableSet hc t
  obtain ⟨ρ,ζ,hρ,q,c⟩ := repair h mg hk hs measurableSet_ball measure_ball_lt_top.ne bound
  have sub := joint_sub F H φ ht
  have vol : dx.real ((F ∆ H) ∩ K) ≤ dx.real ((F ∆ H) ∩ ball x r) :=
    measureReal_mono (inter_subset_inter_right _ hs)
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))
  refine ⟨_,ρ,ζ,hρ,q,(closure_minimal (sub.trans inter_subset_right) hk.isClosed).trans hs,
    (measureReal_mono sub (ne_top_of_le_ne_top hk.measure_lt_top.ne
      (measure_mono inter_subset_right))).trans vol,?_⟩
  have eq (m : Measure E) :
      (∫ y in closedBall x r, φ y ∂m) = ∫ y in K, φ y ∂m := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      by_contra hn
      exact hy (ball_subset_closedBall (hs (subset_tsupport _ hn)))),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        by_contra hn
        exact hy (subset_tsupport _ hn))]
  rw [eq μ,eq σ]
  unfold budget at c
  unfold K at *
  linarith only [c,mul_le_mul_of_nonneg_left vol hl.le]

end Maggi.Water
