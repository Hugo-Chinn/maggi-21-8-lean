import Maggi.Global218
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ : Measure E}
  [IsLocallyFiniteMeasure μ] {F G : Set E} {x z v : E} {r : ℝ}

set_option maxHeartbeats 900000 in
theorem calibrate_sup (h : Represents dx univ F μ (fun _ => v))
    (hv : ‖v‖ = 1) (g : MeasurableSet G) (hr : 0 < r)
    (inc : closure (F ∆ G) ⊆ ball x r) :
    μ (ball x r) ≤ supPerimeter dx G (ball x r) := by
  classical
  by_contra! bad
  obtain ⟨K,ki,kc,big⟩ := measurableSet_ball.exists_lt_isCompact_of_ne_top measure_ball_lt_top.ne bad
  let T := insert x (K ∪ closure (F ∆ G))
  have tc : IsCompact T := (kc.union ((isCompact_closedBall x r).of_isClosed_subset
    isClosed_closure (inc.trans ball_subset_closedBall))).insert x
  have ti : T ⊆ ball x r := insert_subset (mem_ball_self hr) (union_subset ki inc)
  obtain ⟨u,hu,top⟩ := tc.exists_isMaxOn (insert_nonempty _ _)
    (continuous_id.dist (continuous_const (y := x))).continuousOn
  let a := (dist u x+r)/2
  have lt : dist u x < a := by unfold a; linarith [mem_ball.mp (ti hu)]
  have ar : a < r := by unfold a; linarith [mem_ball.mp (ti hu)]
  have sub : T ⊆ ball x a := fun _ hy => mem_ball.mpr ((top hy).trans_lt lt)
  let b : ContDiffBump x := ⟨a,(a+r)/2,dist_nonneg.trans_lt lt,by linarith⟩
  let X := fun y => b y • v
  have one (y : E) (hy : y ∈ ball x a) : X y = v := by
    unfold X
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul]
  have zero (y : E) (hy : y ∉ ball x r) : X y = 0 := by
    unfold X
    rw [b.zero_of_le_dist (by change (a+r)/2 ≤ dist y x; linarith [not_lt.mp (mt mem_ball.mpr hy)]),zero_smul]
  have hs : Function.support X ⊆ closedBall x r := fun y hy =>
    ball_subset_closedBall (by by_contra hn; exact hy (zero y hn))
  have cp : ContDiff ℝ 1 X := b.contDiff.smul contDiff_const
  have cs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) hs
  have su : tsupport X ⊆ ball x r := by
    refine (closure_minimal ?_ isClosed_closedBall).trans
      (closedBall_subset_ball (show (a+r)/2 < r by linarith))
    intro y hy
    by_contra hn
    have h0 : b.rOut ≤ dist y x := (not_le.mp (mt mem_closedBall.mpr hn)).le
    exact hy (by simp [X,b.zero_of_le_dist h0])
  let D := fun y => LinearMap.trace ℝ E (fderiv ℝ X y).toLinearMap
  have van (y : E) (hy : y ∈ F ∆ G) : D y = 0 := by
    have hb : y ∈ ball x a := sub (Or.inr (Or.inr (subset_closure hy)))
    have he : X =ᶠ[𝓝 y] (fun _ => v) :=
      Eventually.mono (isOpen_ball.mem_nhds hb) fun z hz => one z hz
    simp [D,he.fderiv_eq,fderiv_const_apply]
  have eq : F.indicator D = G.indicator D := by
    ext y
    by_cases hf : y ∈ F <;> by_cases hg : y ∈ G
    · simp [hf,hg]
    · simp [hf,hg,van y (.inl ⟨hf,hg⟩)]
    · simp [hf,hg,van y (.inr ⟨hg,hf⟩)]
    simp [hf,hg]
  have cmp : (∫ y in ball x r, ⟪X y,v⟫ ∂μ) = ∫ y in G, D y ∂dx := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [zero y hy]),
      ← h.gaussGreen X cp cs (subset_univ _),
      ← integral_indicator h.measurableSet,← integral_indicator g]
    exact congrArg (fun f => ∫ y, f y ∂dx) eq
  have lo := setIntegral_mono_set (s := K)
    (((cp.continuous.inner (continuous_const (y := v))).continuousOn.integrableOn_compact
      (μ := μ) (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
    (Eventually.of_forall (fun y => by
      change 0 ≤ ⟪X y,v⟫
      simp [X,real_inner_smul_left,real_inner_self_eq_norm_sq,hv,b.nonneg]))
    (Eventually.of_forall fun _ hy => ki hy)
  have ke (y : E) (hy : y ∈ K) : ⟪X y,v⟫ = 1 := by
    rw [one y (sub (.inr (.inl hy))),real_inner_self_eq_norm_sq,hv,one_pow]
  rw [setIntegral_congr_fun kc.measurableSet ke,setIntegral_const,smul_eq_mul,mul_one] at lo
  rw [cmp] at lo
  have adm : Admissible (ball x r) X :=
    ⟨cp,cs,su,fun y => by simp [X,norm_smul,hv,abs_of_nonneg b.nonneg,b.le_one]⟩
  have top : ENNReal.ofReal (∫ y in G, D y ∂dx) ≤ supPerimeter dx G (ball x r) :=
    le_iSup₂_of_le X adm le_rfl
  apply not_le.mpr big
  exact le_trans ((ENNReal.ofReal_toReal kc.measure_lt_top.ne).symm.le.trans
    (ENNReal.ofReal_le_ofReal lo)) top

/-- A nonempty example satisfying the hypotheses of the global supremum theorem. -/
theorem halfspace_sup (dx : Measure E) [dx.IsAddHaarMeasure] [Nontrivial E]
    {m : ℕ} (dim : Module.finrank ℝ E = m+1) (z : E) (hv : ‖v‖ = 1) :
    SupMinimizer dx univ (below z v) 0 1 ∧ z ∈ supReduced dx (below z v) := by
  obtain ⟨σ,hs,h,hz⟩ := halfspace_minimizer (dx := dx) dim z hv
  have q : SupMinimizer dx univ (below z v) 0 1 := by
    refine ⟨h.measurableSet,isOpen_univ,?_,le_rfl,one_pos,by norm_num,?_,?_⟩
    · intro K hk sub
      exact ne_top_of_le_ne_top hk.measure_lt_top.ne (supPerimeter_le h.toRepresents sub hk.measure_lt_top.ne)
    · intro x hx
      rw [h.normalized x hx]
      simp [supPerimeter_eq h.toRepresents isOpen_ball (subset_univ _) measure_ball_lt_top.ne]
    intro x r hr _ _ G hg inc
    exact (supPerimeter_le h.toRepresents (subset_univ _) measure_ball_lt_top.ne).trans
      ((calibrate_sup h.toRepresents hv hg hr inc).trans le_self_add)
  refine ⟨q,?_⟩
  let U := ball z 1
  haveI : IsFiniteMeasure (σ.restrict U) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact measure_ball_lt_top⟩
  have p : Represents dx U (below z v) (σ.restrict U) (fun _ => v) := by
    refine ⟨⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => hv⟩,h.measurableSet,?_⟩
    intro X hc hk sub
    rw [h.gaussGreen X hc hk (subset_univ _),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        have he : X y = 0 := by by_contra hn; exact hy (sub (subset_tsupport _ hn))
        simp [he])]
  apply (reduced_iff_local p (ball_mem_nhds z one_pos)).mpr
  have sup (r : ℝ) (hr : 0 < r) : σ.restrict U (ball z r) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_ball,show ball z r ∩ U = ball z (min r 1) by
      ext; simp [U,mem_ball,lt_min_iff]]
    exact (h.normalized z (mem_univ _)).mp hz _ (lt_min hr one_pos)
  refine ⟨sup,v,hv,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (setAverage_const (sup r hr) measure_ball_lt_top.ne v).symm

end Maggi.Water

#print axioms Maggi.Water.calibrate_sup
#print axioms Maggi.Water.halfspace_sup
#check Maggi.Water.halfspace_sup
