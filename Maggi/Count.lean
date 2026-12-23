import Maggi.Glue

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure] [Nontrivial E]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

variable {x : E} {r : ℝ}

omit [Nontrivial E] in
theorem count_lower {S T : Set E} (hs : MeasurableSet S) (ht : MeasurableSet T)
    {R C : ℝ} (hc : 0 ≤ C)
    (each : ∀ y ∈ S, dx S ≤ dx (ball y R ∩ T))
    (cut : ∀ v ∈ ball (0:E) R, dx {y | y ∈ S ∧ y+v ∈ T} ≤ ENNReal.ofReal C) :
    dx.real S * dx.real S ≤ dx.real (ball 0 R) * C := by
  let U := {z : E × E | z.1 ∈ ball (0:E) R ∧ z.2 ∈ S ∧ z.2+z.1 ∈ T}
  have hu : MeasurableSet U := (measurableSet_ball.preimage measurable_fst).inter
    ((hs.preimage measurable_snd).inter (ht.preimage (measurable_snd.add measurable_fst)))
  have lower : dx S*dx S ≤ (dx.prod dx) U := by
    rw [Measure.prod_apply_symm hu,← setLIntegral_const,← lintegral_indicator hs]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      refine (each y hy).trans ?_
      rw [← measure_preimage_add_right dx y]
      apply measure_mono
      intro v hv
      have hv' : v+y ∈ ball y R ∩ T := hv
      refine ⟨?_,hy,add_comm v y ▸ hv'.2⟩
      simpa [mem_ball,dist_eq_norm] using hv'.1
    rw [indicator_of_not_mem hy]
    exact bot_le
  have hh : dx S * dx S ≤ dx (ball 0 R) * ENNReal.ofReal C := by
    apply lower.trans
    rw [Measure.prod_apply hu,mul_comm,← setLIntegral_const,← lintegral_indicator measurableSet_ball]
    apply lintegral_mono
    intro v
    by_cases hv : v ∈ ball (0:E) R
    · rw [indicator_of_mem hv]
      exact (measure_mono (fun _ hy => hy.2)).trans (cut v hv)
    have hn : Prod.mk v ⁻¹' U = ∅ := eq_empty_of_subset_empty (fun _ hy => (hv hy.1).elim)
    dsimp only
    rw [hn,measure_empty]
    exact bot_le
  have res := ENNReal.toReal_mono (ENNReal.mul_ne_top measure_ball_lt_top.ne
    ENNReal.ofReal_ne_top) hh
  rwa [ENNReal.toReal_mul,ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at res

omit [Nontrivial E] in
theorem shift_estimate (h : Represents dx A F μ ν) (ha : closedBall x r ⊆ A)
    {v : E} {R : ℝ} (hv : ‖v‖ < R) :
    dx {y | y ∈ Fᶜ ∩ ball x r ∧ y+v ∈ F ∩ ball x r} ≤
      ENNReal.ofReal (R * μ.real (closedBall x r)) := by
  by_cases hz : v = 0
  · subst v
    have ht : {y | y ∈ Fᶜ ∩ ball x r ∧ y+(0:E) ∈ F ∩ ball x r} = ∅ :=
      eq_empty_of_subset_empty fun y hy => (hy.1.1 (by simpa using hy.2.1)).elim
    rw [ht,measure_empty]
    exact bot_le
  have hv₀ := norm_pos_iff.mpr hz
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hv₀.ne']
  have he : ‖v‖^2 ≤ 2*(R/2)*⟪w,v⟫ := by
    unfold w
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc ‖v‖⁻¹,
      inv_mul_cancel₀ hv₀.ne',one_mul]
    nlinarith
  have kc := translate_inside h ha hw (half_pos (hv₀.trans hv)) he
  refine le_trans (measure_mono (fun y hy =>
    show (y ∈ ball x r ∧ y+v ∈ ball x r) ∧ y ∈ Fᶜ ∧ y+v ∈ F from
      ⟨⟨hy.1.2,hy.2.2⟩,hy.1.1,hy.2.1⟩)) (kc.trans (ENNReal.ofReal_le_ofReal ?_))
  have hi := (abs_real_inner_le_norm w (avg μ ν x r)).trans
    (show ‖w‖*‖avg μ ν x r‖ ≤ 1 by rw [hw,one_mul]; exact h.toPolar.avg_norm _ _)
  rw [h.toPolar.ball_cost]
  calc
    _ ≤ R/2*(μ.real (closedBall x r)*2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hi).1]) measureReal_nonneg)
      (half_pos (hv₀.trans hv)).le
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem room {a : ℝ} (ha : 0 < a) (hr : a ≤ r) (y : E) (hy : y ∈ ball x r) :
    ∃ p, ball p a ⊆ ball x r ∩ ball y (2*a) := by
  let p := y + (a/r) • (x-y)
  have hr' := ha.trans_le hr
  have hh := mem_ball.mp hy
  have hx : dist p x ≤ r-a := by
    rw [dist_eq_norm,show p-x = (1-a/r) • (y-x) by unfold p; module,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg
        (sub_nonneg.mpr ((div_le_one hr').mpr hr)),← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left hh.le
      (sub_nonneg.mpr ((div_le_one hr').mpr hr))).trans ?_
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hr'.ne']
  have hp : dist p y ≤ a := by
    unfold p
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),← dist_eq_norm,dist_comm]
    exact (mul_le_mul_of_nonneg_left hh.le (by positivity)).trans
      (div_mul_cancel₀ _ hr'.ne').le
  refine ⟨p,fun u hu => ⟨mem_ball.mpr ?_,mem_ball.mpr ?_⟩⟩
  · linarith [mem_ball.mp hu,dist_triangle u p x]
  linarith [mem_ball.mp hu,dist_triangle u p y]

theorem count_phase (dim : Module.finrank ℝ E = m+1)
    (h : Represents dx A F μ ν) (ha : closedBall x r ⊆ A)
    {s : ℝ} (hs : 0 < s) (hr : s ≤ r)
    (size : s^(m+1)*dx.real (ball (0:E) 1) = 2*phase dx F x r) :
    phase dx F x r * phase dx F x r ≤
      dx.real (ball (0:E) (2*s)) * (2*s * μ.real (closedBall x r)) := by
  obtain ⟨S,T,cases',eq⟩ : ∃ S T : Set E,
      ((S = Fᶜ ∩ ball x r ∧ T = F ∩ ball x r) ∨
      (S = F ∩ ball x r ∧ T = Fᶜ ∩ ball x r)) ∧ dx.real S = phase dx F x r := by
    unfold phase
    rcases le_total (dx.real (F ∩ ball x r)) (dx.real (Fᶜ ∩ ball x r)) with l|l
    · exact ⟨_,_,.inr ⟨rfl,rfl⟩,(min_eq_left l).symm⟩
    exact ⟨_,_,.inl ⟨rfl,rfl⟩,(min_eq_right l).symm⟩
  have data : MeasurableSet S ∧ MeasurableSet T ∧ S ⊆ ball x r ∧ T ⊆ ball x r ∧
      ball x r ⊆ S ∪ T := by
    have hf := h.measurableSet
    rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hf.compl.inter measurableSet_ball,hf.inter measurableSet_ball,
        inter_subset_right,inter_subset_right,by tauto_set⟩
    exact ⟨hf.inter measurableSet_ball,hf.compl.inter measurableSet_ball,
      inter_subset_right,inter_subset_right,by tauto_set⟩
  obtain ⟨sm,tm,sb,tb,cover⟩ := data
  rw [← eq]
  apply count_lower sm tm (mul_nonneg (by positivity) measureReal_nonneg)
  · intro y hy
    obtain ⟨p,inc⟩ := room hs hr y (sb hy)
    have sub : ball p s ⊆ S ∪ (ball y (2*s) ∩ T) := by
      intro z hz
      exact (cover (inc hz).1).imp id (fun h => ⟨(inc hz).2,h⟩)
    have hh := (measureReal_mono (μ := dx) sub
      ((measure_mono (union_subset sb (inter_subset_right.trans tb))).trans_lt measure_ball_lt_top).ne).trans
        (measureReal_union_le _ _)
    rw [volume_ball dx dim _ hs.le,size,← eq] at hh
    rw [← ENNReal.ofReal_toReal (show dx S ≠ ⊤ from ((measure_mono sb).trans_lt measure_ball_lt_top).ne)]
    apply (ENNReal.ofReal_le_iff_le_toReal ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne).mpr
    change dx.real S ≤ dx.real (ball y (2*s) ∩ T)
    linarith
  intro v hv
  rw [mem_ball,dist_zero_right] at hv
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact shift_estimate h ha hv
  rw [← measure_preimage_add_right dx (-v)]
  refine (measure_mono ?_).trans (shift_estimate h ha (v := -v) (by simpa using hv))
  intro y hy
  exact ⟨by simpa using hy.2,hy.1⟩

end Maggi.Water
