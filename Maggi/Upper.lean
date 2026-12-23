import Maggi.Perimeter
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section
namespace Maggi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private def tr : (E →L[ℝ] E) →ₗ[ℝ] ℝ where
  toFun T := LinearMap.trace ℝ E T.toLinearMap
  map_add' f g := (LinearMap.trace ℝ E).map_add f.toLinearMap g.toLinearMap
  map_smul' c f := (LinearMap.trace ℝ E).map_smul c f.toLinearMap

/-- Rescale a single smooth field instead of assuming a bound for a family of cutoffs. -/
private theorem cutoff (u : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∀ r : ℝ, 0 < r → ∃ φ : E → ℝ,
      Continuous φ ∧ (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
      (∀ y ∈ closedBall x r, φ y = 1) ∧ (∀ y ∉ closedBall x (2*r), φ y = 0) ∧
      ContDiff ℝ 1 (fun y => φ y • u) ∧
      ∀ y ∈ closedBall x (2*r), ‖tr (fderiv ℝ (fun z => φ z • u) y)‖ ≤ r⁻¹ * C := by
  let b : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  let Y := fun y => b y • u
  have hb : ContDiff ℝ 1 (b : E → ℝ) := b.contDiff (n := 1)
  have hY : ContDiff ℝ 1 Y := hb.smul contDiff_const
  have hc : Continuous (fun y => tr (fderiv ℝ Y y)) :=
    (tr (E := E)).continuous_of_finiteDimensional.comp (hY.continuous_fderiv le_rfl)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C,(norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num))), ?_⟩
  intro x r hr
  let T := fun y : E => r⁻¹ • (y-x)
  have hT : ContDiff ℝ 1 T := contDiff_const.smul (contDiff_id.sub contDiff_const)
  have eq (y : E) : dist (T y) 0 = dist y x / r := by
    rw [dist_zero_right, dist_eq_norm, div_eq_inv_mul]
    simp only [T, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  refine ⟨b ∘ T, hb.continuous.comp hT.continuous, fun _ => ⟨b.nonneg,b.le_one⟩, ?_, ?_,
    hY.comp hT, ?_⟩
  · intro y hy
    apply b.one_of_mem_closedBall
    rw [mem_closedBall, eq]
    exact (div_le_one hr).mpr (mem_closedBall.mp hy)
  · intro y hy
    apply b.zero_of_le_dist
    rw [eq]
    exact (le_div_iff₀ hr).mpr (le_of_not_ge (mt mem_closedBall.mpr hy))
  · intro y hy
    have hTy : T y ∈ closedBall (0:E) 2 := by
      rw [mem_closedBall, eq]
      exact (div_le_iff₀ hr).mpr (mem_closedBall.mp hy)
    have dt : HasFDerivAt T (r⁻¹ • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul _
    have dy := ((hY.differentiable le_rfl (T y)).hasFDerivAt.comp y dt).fderiv
    change ‖tr (fderiv ℝ (Y ∘ T) y)‖ ≤ _
    rw [dy, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, map_smul,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left (hC _ hTy) (by positivity)

variable [MeasurableSpace E] [BorelSpace E] {μ dx : Measure E} [IsLocallyFiniteMeasure μ]
  {ν : E → E} {A F : Set E} {x u : E}

private theorem cutoff_mass (p : Polar μ ν) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r)
    {φ : E → ℝ} (hc : Continuous φ) (hb : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hi : ∀ y ∈ closedBall x r, φ y = 1) (ho : ∀ y ∉ closedBall x (2*r), φ y = 0) :
    μ.real (closedBall x r) ≤ (∫ y, ⟪φ y • u, ν y⟫ ∂μ) + cost μ ν (closedBall x (2*r)) u := by
  let B := closedBall x (2*r)
  have h1 : IntegrableOn (fun _ => (1:ℝ)) B μ :=
    integrableOn_const.mpr (.inr measure_closedBall_lt_top)
  have hφ : IntegrableOn φ B μ := Integrable.mono' h1 hc.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hb y).1]; exact (hb y).2)
  have huν : IntegrableOn (fun y => ⟪u, ν y⟫) B μ :=
    Integrable.const_inner u (p.integrable measure_closedBall_lt_top.ne)
  have hf : IntegrableOn (fun y => ⟪φ y • u, ν y⟫) B μ := by
    apply Integrable.mono' h1 ((hc.smul continuous_const).aestronglyMeasurable.inner
      p.measurable.restrict)
    filter_upwards [ae_restrict_of_ae p.unit] with y hy
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_smul, hu, hy, mul_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (hb y).1]
    exact (hb y).2
  calc
    μ.real (closedBall x r) = ∫ y in closedBall x r, φ y ∂μ := by
      rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => (1:ℝ)) hi,
        setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ y in B, φ y ∂μ := setIntegral_mono_set hφ (Eventually.of_forall fun y => (hb y).1)
      (Eventually.of_forall fun _ hy => closedBall_subset_closedBall (by linarith : r ≤ 2*r) hy)
    _ ≤ _ := by
      have he : (∫ y in B, ⟪φ y • u, ν y⟫ ∂μ) = ∫ y, ⟪φ y • u, ν y⟫ ∂μ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [ho y hy]
      have hcost : IntegrableOn (fun y => 1 - ⟪u, ν y⟫) B μ := Integrable.sub h1 huν
      rw [← he, cost]
      refine le_trans ?_ (integral_add hf hcost).le
      apply integral_mono_ae hφ (hf.add hcost)
      filter_upwards [ae_restrict_of_ae p.unit] with y hy
      have hin := real_inner_le_norm u (ν y)
      rw [hu, hy, one_mul] at hin
      simp only [Pi.add_apply, Pi.sub_apply, real_inner_smul_left]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hb y).2) (sub_nonneg.mpr hin)]

variable [dx.IsAddHaarMeasure] {m : ℕ}

set_option maxHeartbeats 700000 in
private theorem flux (h : Represents dx A F μ ν) (dim : Module.finrank ℝ E = m+1)
    (hu : ‖u‖ = 1) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → closedBall x (2*r) ⊆ A →
      μ.real (closedBall x r) ≤ C*r^m + cost μ ν (closedBall x (2*r)) u := by
  obtain ⟨C,hC,hb⟩ := cutoff u
  refine ⟨C*2^(m+1)*dx.real (ball 0 1), ?_⟩
  intro r hr ha
  obtain ⟨φ,hc,hφ,hi,ho,hd,hdiv⟩ := hb x r hr
  let X := fun y => φ y • u
  let B := closedBall x (2*r)
  have hz : ∀ y ∉ B, X y = 0 := fun y hy => by simp [X, ho y hy]
  have hs : tsupport X ⊆ B := closure_minimal
    (fun y hy => by by_contra hn; exact hy (hz y hn)) isClosed_closedBall
  have gg := h.gaussGreen X hd (HasCompactSupport.intro (isCompact_closedBall _ _) hz) (hs.trans ha)
  refine (cutoff_mass h.toPolar hu hr hc hφ hi ho).trans (add_le_add ?_ le_rfl)
  rw [← gg]
  let f := fun y => tr (fderiv ℝ X y)
  have eq : (∫ y in B, f y ∂dx.restrict F) = ∫ y, f y ∂dx.restrict F := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [f, fderiv_of_not_mem_tsupport ℝ (mt (fun h => hs h) hy : y ∉ tsupport X)]
  have hmass : (dx.restrict F) B ≤ dx B := Measure.restrict_le_self _
  have hvol : dx.real B = (2*r)^(m+1) * dx.real (ball 0 1) := by
    rw [measureReal_def, dx.addHaar_closedBall x (by positivity), dim, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  change (∫ y, f y ∂dx.restrict F) ≤ _
  rw [← eq]
  calc
    _ ≤ _ := le_abs_self _
    _ ≤ r⁻¹*C*(dx.restrict F).real B :=
      norm_setIntegral_le_of_norm_le_const (hmass.trans_lt measure_closedBall_lt_top) hdiv
    _ ≤ r⁻¹*C*dx.real B := mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono measure_closedBall_lt_top.ne hmass) (by positivity)
    _ = _ := by rw [hvol, mul_pow, pow_succ r]; field_simp; ring

/- A small fraction of the mass at twice the radius can be absorbed by
induction, starting on the compact range of radii [b, 2b]. -/
omit [dx.IsAddHaarMeasure] in
private theorem absorb {b C : ℝ} (hb : 0 < b)
    (step : ∀ r : ℝ, 0 < r → r < b →
      μ.real (closedBall x r) ≤ C*r^m + μ.real (closedBall x (2*r)) * (1/(2*2^m))) :
    ∃ U : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (closedBall x r) ≤ U*r^m := by
  let U := max (2*C) (μ.real (closedBall x (2*b)) / b^m)
  have hU : μ.real (closedBall x (2*b)) ≤ U*b^m :=
    (div_le_iff₀ (pow_pos hb m)).mp (le_max_right _ _)
  have hU0 : 0 ≤ U := le_trans (by positivity : 0 ≤ μ.real (closedBall x (2*b)) / b^m)
    (le_max_right _ _)
  have base (r : ℝ) (hr : b ≤ r) (hr' : r ≤ 2*b) :
      μ.real (closedBall x r) ≤ U*r^m :=
    (measureReal_mono (closedBall_subset_closedBall hr') measure_closedBall_lt_top.ne).trans
      (hU.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hr _) hU0))
  have ind (k : ℕ) : ∀ r : ℝ, 0 < r → r ≤ 2*b → b ≤ 2^k*r →
      μ.real (closedBall x r) ≤ U*r^m := by
    induction k with
    | zero =>
      intro r _ hr hr'
      exact base r (by simpa using hr') hr
    | succ k ih =>
      intro r hr hr' hk
      rcases le_or_gt b r with h | h
      · exact base r h hr'
      rw [pow_succ, mul_assoc] at hk
      have hh := ih (2*r) (by positivity) (by linarith) hk
      refine (step r hr h).trans ?_
      calc
        _ ≤ C*r^m + (U*(2*r)^m) * (1/(2*2^m)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (by positivity))
        _ = (C+U/2)*r^m := by rw [mul_pow]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 2*C ≤ U from le_max_left _ _])
          (by positivity)
  refine ⟨U, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with r hr hr'
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (b/r) (by norm_num : (1:ℝ) < 2)
  exact ind k r (mem_Ioi.mp hr) (by linarith [mem_Iio.mp hr']) ((div_lt_iff₀ (mem_Ioi.mp hr)).mp hk).le

/-- Upper density at a reduced point follows from Gauss-Green alone. -/
theorem Represents.upper (h : Represents dx A F μ ν) (dim : Module.finrank ℝ E = m+1)
    (hA : A ∈ 𝓝 x) (hu : ‖u‖ = 1)
    (lim : Tendsto (avg μ ν x) (𝓝[>] (0:ℝ)) (𝓝 u)) :
    ∃ U : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (closedBall x r) ≤ U*r^m := by
  obtain ⟨C,hC⟩ := flux (x := x) h dim hu
  have hl : Tendsto (fun r => 1 - ⟪u, avg μ ν x r⟫) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [real_inner_self_eq_norm_sq, hu] using
      (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) lim)
  obtain ⟨V,hV,hsmall⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hl.eventually_lt_const (by positivity : (0:ℝ) < 1/(2*2^m)))
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨e,he,he'⟩ := Metric.mem_nhds_iff.mp hA
  refine absorb (b := min d e / 2) (C := C) (by positivity) ?_
  intro r hr hr'
  have hd2 : 2*r < d := by linarith [min_le_left d e]
  have he2 : 2*r < e := by linarith [min_le_right d e]
  have hsmall' : 1 - ⟪u, avg μ ν x (2*r)⟫ < 1/(2*2^m) :=
    hsmall ⟨hd' (by rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos (by positivity)]; exact hd2),
      by exact mem_Ioi.mpr (by positivity)⟩
  refine (hC r hr ((closedBall_subset_ball he2).trans he')).trans ?_
  rw [h.toPolar.ball_cost]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall'.le measureReal_nonneg)

end Maggi
