import Maggi.Translate

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure dx]
  {ν : E → E} {A F : Set E} {x w v : E} {r L : ℝ} {φ : E → ℝ}

open scoped symmDiff

/-- BV gluing estimate. A threshold of a Lipschitz cutoff selects a competitor.
The bound is independent of any minimization hypothesis. -/
def Glue (dx : Measure E) (A : Set E) : Prop :=
  ∀ (F H : Set E) (μ σ : Measure E) (ν : E → E),
    IsLocallyFiniteMeasure μ → IsLocallyFiniteMeasure σ → Represents dx A F μ ν →
    ((∃ η, Represents dx A H σ η) ∨ (H = ∅ ∨ H = univ) ∧ σ = 0) →
    ∀ (x : E) (r : ℝ), 0 < r → closedBall x r ⊆ A →
    ∀ (φ : E → ℝ) (L : ℝ), 0 < L → Continuous φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
      tsupport φ ⊆ ball x r →
      (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, |φ y - φ z| ≤ L*dist y z) →
    ∃ (G : Set E) (ρ : Measure E) (ζ : E → E), IsLocallyFiniteMeasure ρ ∧
      Represents dx A G ρ ζ ∧ closure (F ∆ G) ⊆ ball x r ∧
      dx.real (F ∆ G) ≤ dx.real ((F ∆ H) ∩ ball x r) ∧
      ρ.real (ball x r) + (∫ y in closedBall x r, φ y ∂μ) ≤
        μ.real (ball x r) + (∫ y in closedBall x r, φ y ∂σ) +
        L * dx.real ((F ∆ H) ∩ ball x r)

structure Iso (dx : Measure E) (A F : Set E) (μ : Measure E) (m : ℕ) where
  I : ℝ
  hI : 0 ≤ I
  bound : ∀ x ∈ A ∩ frontier F, ∀ r : ℝ, 0 < r → closedBall x r ⊆ A →
    phaseRadius m dx F x r ^ m ≤ I * μ.real (closedBall x r)

variable {m : ℕ} {σ : Measure E} [IsLocallyFiniteMeasure σ] {η : E → E}
  {H : Set E} {Λ r₀ : ℝ}

theorem Glue.compare (gl : Glue dx A) (h : Minimizer dx A F μ ν Λ r₀)
    (p : Represents dx A H σ η) (hr : 0 < r) (hr' : r < r₀)
    (ha : closedBall x r ⊆ A) (hl : 0 < L) (hc : Continuous φ)
    (hb : ∀ y, φ y ∈ Icc (0:ℝ) 1) (hs : tsupport φ ⊆ ball x r)
    (lip : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, |φ y - φ z| ≤ L*dist y z) :
    (∫ y in closedBall x r, φ y ∂μ) ≤ (∫ y in closedBall x r, φ y ∂σ) +
      (L+Λ)*dx.real ((F ∆ H) ∩ ball x r) := by
  obtain ⟨G,ρ,ζ,hρ,rep,inc,vol,cut⟩ := gl F H μ σ ν inferInstance inferInstance
    h.toRepresents (.inl ⟨η,p⟩) x r hr ha φ L hl hc hb hs lip
  have cmp := h.real_compare hr hr' ha rep inc
  linarith only [cmp,cut,mul_le_mul_of_nonneg_left vol h.hΛ]

def Glue.cuts (gl : Glue dx A) (h : Represents dx A F μ ν)
    (i : Iso dx A F μ m) : Cuts dx A F μ m where
  I := i.I
  J := 2
  hI := i.hI
  hJ := by norm_num
  iso := i.bound
  cut := by
    intro x _ s t hs hst ha
    obtain ⟨H,hH,vol⟩ : ∃ H : Set E, (H = ∅ ∨ H = univ) ∧
        dx.real ((F ∆ H) ∩ ball x t) = phase dx F x t := by
      unfold phase
      rcases le_total (dx.real (F ∩ ball x t)) (dx.real (Fᶜ ∩ ball x t)) with hl | hl
      · exact ⟨∅,Or.inl rfl,by rw [min_eq_left hl,show F ∆ ∅ = F by ext; simp [Set.mem_symmDiff]]⟩
      exact ⟨univ,Or.inr rfl,by rw [min_eq_right hl,show F ∆ univ = Fᶜ by ext; simp [Set.mem_symmDiff]]⟩
    let l := 2/(t-s)
    have hl : 0 < l := by unfold l; exact div_pos (by norm_num) (sub_pos.mpr hst)
    let φ := fun y => max (1-l*max (dist y x-s) 0) 0
    have hc : Continuous φ := by unfold φ; fun_prop
    have hb (y : E) : φ y ∈ Icc (0:ℝ) 1 :=
      ⟨le_max_right _ _, max_le (sub_le_self _ (by positivity)) zero_le_one⟩
    have supp : tsupport φ ⊆ ball x t := by
      refine (closure_minimal ?_ (show IsClosed (closedBall x ((s+t)/2)) from isClosed_closedBall)).trans (closedBall_subset_ball (by linarith))
      intro y hy
      by_contra hn
      have he : 1 ≤ l*max (dist y x-s) 0 := by
        unfold l
        rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hst)]
        linarith [not_le.mp (mt mem_closedBall.mpr hn),le_max_left (dist y x-s) 0]
      exact hy (max_eq_right (sub_nonpos.mpr he))
    have lip (y z : E) : |φ y-φ z| ≤ l*dist y z := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos hl]
      apply mul_le_mul_of_nonneg_left _ hl.le
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_right,dist_comm y z]
      exact abs_dist_sub_le _ _ _
    obtain ⟨G,ρ,ζ,hρ,rep,inc,vv,cut⟩ := gl F H μ 0 ν inferInstance inferInstance
      h (.inr ⟨hH,rfl⟩) x t (hs.trans hst) ha φ l hl hc hb supp (fun y _ z _ => lip y z)
    have low := setIntegral_mono_set (s := closedBall x s)
      (hc.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall x t))
      (Eventually.of_forall fun y => (hb y).1)
      (Eventually.of_forall fun _ hy => closedBall_subset_closedBall hst.le hy)
    have eq (y : E) (hy : y ∈ closedBall x s) : φ y = 1 := by
      simp [φ,max_eq_right (sub_nonpos.mpr (mem_closedBall.mp hy))]
    rw [setIntegral_congr_fun measurableSet_closedBall eq,setIntegral_const,smul_eq_mul,mul_one] at low
    rw [vol] at vv cut
    simp only [Measure.restrict_zero,integral_zero_measure,add_zero] at cut
    refine ⟨G,ρ,ζ,hρ,rep,inc,vv,(add_le_add le_rfl low).trans ?_⟩
    rwa [show (2:ℝ)*phase dx F x t/(t-s) = l*phase dx F x t by unfold l; ring]

end Maggi.Water
