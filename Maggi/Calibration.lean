import Maggi.Glue

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure dx]
  {ν : E → E} {A F : Set E} {x w v : E} {r L : ℝ} {φ : E → ℝ}

open scoped symmDiff
variable {G : Set E} {ρ : Measure E} [IsLocallyFiniteMeasure ρ] {ζ : E → E}

set_option maxHeartbeats 900000 in
omit [IsLocallyFiniteMeasure dx] in
theorem calibrate (h : Represents dx A F μ (fun _ => v)) (hv : ‖v‖ = 1)
    (g : Represents dx A G ρ ζ) (hr : 0 < r) (ha : closedBall x r ⊆ A)
    (inc : closure (F ∆ G) ⊆ ball x r) :
    μ.real (ball x r) ≤ ρ.real (ball x r) := by
  suffices μ (ball x r) ≤ ρ (ball x r) from ENNReal.toReal_mono measure_ball_lt_top.ne this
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
  let b : ContDiffBump x := ⟨a,r,dist_nonneg.trans_lt lt,ar⟩
  let X := fun y => b y • v
  have one (y : E) (hy : y ∈ ball x a) : X y = v := by
    unfold X
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul]
  have zero (y : E) (hy : y ∉ ball x r) : X y = 0 := by
    unfold X
    rw [b.zero_of_le_dist (not_lt.mp (mt mem_ball.mpr hy)),zero_smul]
  have hs : Function.support X ⊆ closedBall x r := fun y hy =>
    ball_subset_closedBall (by by_contra hn; exact hy (zero y hn))
  have cp : ContDiff ℝ 1 X := b.contDiff.smul contDiff_const
  have cs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) hs
  have su := (closure_minimal hs isClosed_closedBall).trans ha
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
  have cmp : (∫ y in ball x r, ⟪X y,v⟫ ∂μ) = ∫ y in ball x r, ⟪X y,ζ y⟫ ∂ρ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [zero y hy]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [zero y hy]),
      ← h.gaussGreen X cp cs su,← g.gaussGreen X cp cs su,
      ← integral_indicator h.measurableSet,← integral_indicator g.measurableSet]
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
  rw [setIntegral_congr_fun kc.measurableSet ke,setIntegral_const,smul_eq_mul,mul_one,cmp] at lo
  have up : ‖∫ y in ball x r, ⟪X y,ζ y⟫ ∂ρ‖ ≤ 1*ρ.real (ball x r) := by
    apply norm_setIntegral_le_of_norm_le_const_ae measure_ball_lt_top
    filter_upwards [ae_restrict_of_ae g.unit] with y hy
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by
      simp [X,norm_smul,hv,hy,abs_of_nonneg b.nonneg,b.le_one])
  rw [one_mul,Real.norm_eq_abs] at up
  exact (not_le.mpr (ENNReal.toReal_lt_toReal measure_ball_lt_top.ne kc.measure_lt_top.ne |>.mpr big))
    (lo.trans ((le_abs_self _).trans up))

omit [IsLocallyFiniteMeasure dx] in
theorem Glue.flat_compare (gl : Glue dx A) (h : Represents dx A F μ (fun _ => v))
    (hv : ‖v‖ = 1) (p : Represents dx A G ρ ζ) (hr : 0 < r)
    (ha : closedBall x r ⊆ A) (hl : 0 < L) (hc : Continuous φ)
    (hb : ∀ y, φ y ∈ Icc (0:ℝ) 1) (hs : tsupport φ ⊆ ball x r)
    (lip : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, |φ y - φ z| ≤ L*dist y z) :
    (∫ y in closedBall x r, φ y ∂μ) ≤ (∫ y in closedBall x r, φ y ∂ρ) +
      L*dx.real ((F ∆ G) ∩ ball x r) := by
  obtain ⟨H,σ,η,hσ,rep,inc,_,cut⟩ := gl F G μ ρ _ inferInstance inferInstance
    h (.inl ⟨ζ,p⟩) x r hr ha φ L hl hc hb hs lip
  linarith only [calibrate h hv rep hr ha inc,cut]

end Maggi.Water
