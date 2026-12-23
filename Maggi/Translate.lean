import Maggi.Sweep
import Maggi.Blowup

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] [dx.IsAddHaarMeasure] [Nontrivial E]
  {ν : E → E} {m : ℕ} {Λ r₀ : ℝ} {A F : Set E}

set_option maxHeartbeats 850000 in
omit [Nontrivial E] in
theorem translate_inside (h : Represents dx A F μ ν) {x w v : E} {r L : ℝ}
    (ha : closedBall x r ⊆ A) (hw : ‖w‖ = 1) (hl : 0 < L) (hdir : ‖v‖^2 ≤ 2*L*⟪w,v⟫) :
    dx {y | (y ∈ ball x r ∧ y+v ∈ ball x r) ∧ y ∈ Fᶜ ∧ y+v ∈ F} ≤
      ENNReal.ofReal (L*cost μ ν (closedBall x r) w) := by
  let U := ball x r ∩ (fun y => y+v) ⁻¹' ball x r
  have uo : IsOpen U := isOpen_ball.inter (isOpen_ball.preimage (continuous_id.add (continuous_const (y := v))))
  let S := {y | y ∈ U ∧ y ∈ Fᶜ ∧ y+v ∈ F}
  let D := closedBall x r ∩ F
  let C := L*cost μ ν (closedBall x r) w
  have hc : 0 ≤ C := mul_nonneg hl.le (h.toPolar.nonneg hw _)
  have sm : MeasurableSet S := uo.measurableSet.inter
    (h.measurableSet.compl.inter (h.measurableSet.preimage (measurable_id.add_const v)))
  have dm : MeasurableSet D := measurableSet_closedBall.inter h.measurableSet
  have fd : dx D ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne
  change dx S ≤ ENNReal.ofReal C
  by_contra! big
  obtain ⟨K,ki,kc,lk⟩ := sm.exists_lt_isCompact_of_ne_top
    ((measure_mono (show S ⊆ ball x r from fun _ hy => hy.1.1)).trans_lt measure_ball_lt_top).ne big
  have gap : C < dx.real K := (ENNReal.ofReal_lt_iff_lt_toReal hc kc.measure_lt_top.ne).mp lk
  obtain ⟨J,ji,jc,tiny⟩ := dm.exists_isCompact_diff_lt fd
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr gap)).ne'
  have tin : dx.real (D \ J) < dx.real K-C :=
    (ENNReal.lt_ofReal_iff_toReal_lt ((measure_mono diff_subset).trans_lt
      (lt_top_iff_ne_top.mpr fd)).ne).mp tiny
  have ku : K ⊆ U ∩ Jᶜ :=
    fun _ hy => ⟨(ki hy).1,fun hj => (ki hy).2.1 (ji hj).2⟩
  obtain ⟨φ,cp,bp,one,zero⟩ := compact_cutoff kc (uo.inter jc.isClosed.isOpen_compl) ku
  have hh := sweep_bound h ha hw hl hdir cp bp
    (fun y hy => by by_contra hn; exact hy (zero y (fun hz => hn hz.1)))
  have high : (∫ y in D, φ y ∂dx) ≤ dx.real (D \ J) := by
    have hi := (cp.continuous.continuousOn.integrableOn_compact
      (μ := dx) (isCompact_closedBall x r)).mono_set (show D ⊆ _ from inter_subset_left)
    have i1 : Integrable (fun _ => (1:ℝ)) (dx.restrict D) :=
      integrableOn_const.mpr (.inr (lt_top_iff_ne_top.mpr fd))
    have le := integral_mono hi (i1.indicator jc.isClosed.measurableSet.compl)
      (show φ ≤ Jᶜ.indicator (fun _ => (1:ℝ)) from by
        intro y
        by_cases hj : y ∈ Jᶜ
        · rw [indicator_of_mem hj]
          exact (bp y).2
        rw [indicator_of_not_mem hj,zero y (fun hz => hj hz.2)])
    rw [integral_indicator jc.isClosed.measurableSet.compl,setIntegral_const,
      measureReal_restrict_apply jc.isClosed.measurableSet.compl,inter_comm,smul_eq_mul,mul_one] at le
    exact le
  let T := (fun y => y + -v) ⁻¹' K
  have tm : MeasurableSet T := kc.measurableSet.preimage (measurable_id.add_const _)
  have ti : T ⊆ D := by
    intro y hy
    have hy' : y-v ∈ S := ki (by rw [sub_eq_add_neg]; exact hy)
    have hf := hy'.2.2
    rw [sub_add_cancel] at hf
    have hyb : y-v+v ∈ ball x r := hy'.1.2
    rw [sub_add_cancel] at hyb
    exact ⟨ball_subset_closedBall hyb,hf⟩
  have low : dx.real K ≤ ∫ y in D, φ (y-v) ∂dx := by
    have cont : Continuous (fun y => φ (y-v)) := cp.continuous.comp (continuous_id.sub continuous_const)
    have hi := (cont.continuousOn.integrableOn_compact
      (μ := dx) (isCompact_closedBall x r)).mono_set (show D ⊆ _ from inter_subset_left)
    have hle := setIntegral_mono_set (s := T) hi (Eventually.of_forall fun y => (bp (y-v)).1)
      (Eventually.of_forall fun _ hy => ti hy)
    have eq : dx.real T = dx.real K := congrArg ENNReal.toReal (measure_preimage_add_right dx (-v) K)
    rw [setIntegral_congr_fun tm (g := fun _ => (1:ℝ)) (fun y hy => one (y-v) (by rw [sub_eq_add_neg]; exact hy)),
      setIntegral_const,smul_eq_mul,mul_one,eq] at hle
    exact hle
  change (∫ y in D, φ (y-v) ∂dx) ≤ C + ∫ y in D, φ y ∂dx at hh
  linarith

omit [Nontrivial E] in
theorem translate_of_gauss (h : Represents dx A F μ ν) : Translate dx A F μ ν := by
  intro x r hr ha w hw v hv L hl hdir
  refine (measure_mono ?_).trans (translate_inside h ha hw hl hdir)
  intro y hy
  have hi := mem_ball.mp hy.1
  have eq : dist (y+v) y = ‖v‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  exact ⟨⟨mem_ball.mpr (by linarith),mem_ball.mpr (by linarith [dist_triangle (y+v) y x])⟩,hy.2⟩

theorem tangent_of_cuts (h : Minimizer dx A F μ ν Λ r₀)
    (dim : Module.finrank ℝ E = m+1) (hm : 0 < m) (c : Cuts dx A F μ m) :
    TangentLaw μ ν A F :=
  tangent_of_translate h dim hm c (translate_of_gauss h.toRepresents)

end Maggi.Water
