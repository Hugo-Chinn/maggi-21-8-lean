import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Maggi.Global218
import Maggi.Halfspace

#print axioms Maggi.forcing_rate
#print axioms Maggi.energy_step
#print axioms Maggi.tilt_of_two_cases
#print axioms Maggi.iterate
#print axioms Maggi.limit_bound
#print axioms Maggi.scale
#print axioms Maggi.Patch.normal
#print axioms Maggi.Patch.regular
#print axioms Maggi.reduced_open
#print axioms Maggi.null_of_density
#print axioms Maggi.graph_of_cones
#print axioms Maggi.regularity_of_inputs

#print axioms Maggi.Polar.ball_limits
#print axioms Maggi.Polar.reduced_eq
#print axioms Maggi.Polar.concentrated
#print axioms Maggi.Polar.square
#print axioms Maggi.Polar.deviation
#print axioms Maggi.Polar.initial
#print axioms Maggi.Polar.compare
#print axioms Maggi.Polar.singular
#print axioms Maggi.Minimizer.inf_le
#print axioms Maggi.Minimizer.defect
#print axioms Maggi.Minimizer.boundary
#print axioms Maggi.Represents.upper
#print axioms Maggi.noncollapse
#print axioms Maggi.Cuts.phases
#print axioms Maggi.Cuts.lower
#print axioms Maggi.choose_scale
#print axioms Maggi.Improvement.decay
#print axioms Maggi.Decay.tilt
#print axioms Maggi.Decay.patch
#print axioms Maggi.Minimizer.build_patch
#print axioms Maggi.Minimizer.normals
#print axioms Maggi.Minimizer.relatively_open
#print axioms Maggi.Minimizer.singular_null
#print axioms Maggi.Frame.separation
#print axioms Maggi.Frame.slope_lip
#print axioms Maggi.Frame.remainder
#print axioms Maggi.chart_of_normals
#print axioms Maggi.Minimizer.conditional_21_8

#check Maggi.Minimizer.conditional_21_8

-- Waterdrop approach. The final type prints the remaining inputs.
#print axioms Maggi.Water.Slab.compare
#print axioms Maggi.Water.coordinates
#print axioms Maggi.Water.Slab.cover
#print axioms Maggi.Water.Step.track
#print axioms Maggi.Water.Track.pair
#print axioms Maggi.Water.Track.tangent
#print axioms Maggi.Water.graph_of_bounds
#print axioms Maggi.Water.field_of_tracks
#print axioms Maggi.Water.Field.bounds
#print axioms Maggi.Water.Field.graph
#print axioms Maggi.Water.Field.reduced
#print axioms Maggi.Water.patch
#print axioms Maggi.Water.kernel_estimate
#print axioms Maggi.Water.moments
#print axioms Maggi.Water.Slab.orient
#print axioms Maggi.Water.Means.cancel
#print axioms Maggi.Water.Means.linear
#print axioms Maggi.Water.improve
#print axioms Maggi.Water.raw_deriv
#print axioms Maggi.Water.mean_of_rate
#print axioms Maggi.Water.balance_bound
#print axioms Maggi.Water.Balance.mean
#print axioms Maggi.Water.Balance.lower
#print axioms Maggi.Water.Balance.means
#print axioms Maggi.Water.Estimates.density
#print axioms Maggi.Water.Estimates.singular
#print axioms Maggi.Water.Estimates.step
#print axioms Maggi.Water.conditional_21_8
#print axioms Maggi.Water.probe_c1
#print axioms Maggi.Water.probe_div
#print axioms Maggi.Water.balance_of_variation
#print axioms Maggi.Water.local_change
#print axioms Maggi.Water.first_variation
#print axioms Maggi.Water.scale_integral
#print axioms Maggi.Water.weighted_limit
#print axioms Maggi.Water.seed_of_mass
#print axioms Maggi.Water.MassBounds.density_one
#print axioms Maggi.Water.MassBounds.estimates
#print axioms Maggi.Water.from_transport
#check Maggi.Water.from_transport

#print axioms Maggi.Cuts.phase_lower
#print axioms Maggi.Water.half_slab
#print axioms Maggi.Water.half_zero
#print axioms Maggi.Water.half_chart
#print axioms Maggi.Water.closure_volume
#print axioms Maggi.Water.pairs
#print axioms Maggi.Water.wrong_order
#print axioms Maggi.Water.tangent_of_translate
#print axioms Maggi.Water.compact_cutoff
#print axioms Maggi.Water.sweep_deriv
#print axioms Maggi.Water.sweep_flux
#print axioms Maggi.Water.sweep_bound
#print axioms Maggi.Water.translate_inside
#print axioms Maggi.Water.translate_of_gauss
#print axioms Maggi.Water.tangent_of_cuts
#print axioms Maggi.Water.Glue.compare
#print axioms Maggi.Water.Glue.cuts
#print axioms Maggi.Water.pack_strip
#print axioms Maggi.Water.strip_volume
#print axioms Maggi.Water.profile_bounds
#print axioms Maggi.Water.recenter
#print axioms Maggi.Water.calibrate
#print axioms Maggi.Water.Glue.flat_compare
#print axioms Maggi.Water.single
#print axioms Maggi.Water.count_lower
#print axioms Maggi.Water.shift_estimate
#print axioms Maggi.Water.room
#print axioms Maggi.Water.count_phase
#print axioms Maggi.Water.phase_half
#print axioms Maggi.Water.iso_of_gauss
#print axioms Maggi.Water.cut_upper
#print axioms Maggi.Water.bounds_of_glue
#print axioms Maggi.Water.from_bv
#check Maggi.Water.from_bv
#print axioms Maggi.Water.split_exists
#print axioms Maggi.Water.Split.product_eq
#print axioms Maggi.Water.product_flux
#print axioms Maggi.Water.Split.scalar_flux
#print axioms Maggi.Water.Split.green
#print axioms Maggi.Water.Split.area_mass
#print axioms Maggi.Water.weight_pos
#print axioms Maggi.Water.planes_of_haar
#print axioms Maggi.Water.jacobi_zero
#print axioms Maggi.Water.surface_zero
#print axioms Maggi.Water.area_rate
#print axioms Maggi.Water.motion_small
#print axioms Maggi.Water.Motion.back
#print axioms Maggi.Water.WeakDiv.mollify
#print axioms Maggi.Water.weak_green
#print axioms Maggi.Water.Motion.piola
#print axioms Maggi.Water.Motion.flux
#print axioms Maggi.Water.total_polar
#print axioms Maggi.Water.Motion.represented
#print axioms Maggi.Water.jacobi
#print axioms Maggi.Water.Motion.sample_diff
#print axioms Maggi.Water.Motion.test_deriv
#print axioms Maggi.Water.variation_of_tests
#print axioms Maggi.Water.volume_cost
#print axioms Maggi.Water.transport_of_green
#print axioms Maggi.Water.from_glue
#check Maggi.Water.from_glue
#print axioms Maggi.Water.dominated_lift
#print axioms Maggi.Water.scalar_mass
#print axioms Maggi.Water.norm_l1_l2
#print axioms Maggi.Water.hilbert_flux
#print axioms Maggi.Water.local_polar
#print axioms Maggi.Water.repair
#print axioms Maggi.Water.outside_lip
#print axioms Maggi.Water.moll_lip
#print axioms Maggi.Water.transition_mono
#print axioms Maggi.Water.transition_pos
#print axioms Maggi.Water.rate_integral
#print axioms Maggi.Water.value_integral
#print axioms Maggi.Water.select_level
#print axioms Maggi.Water.expense_average
#print axioms Maggi.Water.weighted_green
#print axioms Maggi.Water.blend_deriv
#print axioms Maggi.Water.symm_source
#print axioms Maggi.Water.mixed_bound
#print axioms Maggi.Water.mixed_limit
#print axioms Maggi.Water.choose_patch
#print axioms Maggi.Water.glue_of_haar
#print axioms Maggi.Water.theorem21_8
#check Maggi.Water.theorem21_8
#print axioms Maggi.Water.supPerimeter_eq
#print axioms Maggi.Water.represents_of_sup
#print axioms Maggi.Water.theorem21_8_sup
#print axioms Maggi.Water.halfspace_minimizer
#print axioms Maggi.Water.SupMinimizer.toMinimizer
#print axioms Maggi.Water.cutoff_flux
#print axioms Maggi.Water.open_avg_eq
#print axioms Maggi.Water.avg_germ
#print axioms Maggi.Water.reduced_iff_local
#print axioms Maggi.Water.normal_local
#print axioms Maggi.Water.local_patch
#print axioms Maggi.Water.lift_chart
#print axioms Maggi.Water.theorem21_8_global
#check Maggi.Water.theorem21_8_global

-- A horizontal line, parametrized by ℝ. A nonzero volume-error term is allowed.
namespace Flat
open Maggi Filter Set Metric MeasureTheory
open scoped Topology ENNReal

noncomputable def avg (_x _t : ℝ) : ℝ := 1

lemma all_reduced : reduced avg = univ := by
  ext x
  exact iff_of_true ⟨1, by norm_num [Real.dist_eq], tendsto_const_nhds⟩ (mem_univ _)

noncomputable def flatPatch (S : Set ℝ) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1/2) :
    Patch avg S γ where
  hR := one_pos
  a := 1/2
  D := 1/4
  b := 1
  ε := 1
  C := 1
  u := 1
  e := fun _ _ w => if w = 1 then 0 else 2
  ha := by norm_num
  ha1 := by norm_num
  hg := hγ
  hg1 := hγ1
  hD := by norm_num
  hb := by norm_num
  hC := by norm_num
  small := by norm_num
  start := by intros; norm_num [energy, max_le_iff]
  unit := by
    intro x hx j w hw
    by_cases h : w = 1
    · norm_num [h, Real.dist_eq]
    · norm_num [energy, h, max_le_iff] at hw
  tilt := by
    intro x hx j w hw
    by_cases h : w = 1
    · subst w
      refine ⟨1, ?_, ?_⟩
      · simp only [if_true]
        exact mul_nonneg (sq_nonneg _) (le_max_left _ _)
      · rw [dist_self]; positivity
    · norm_num [energy, h, max_le_iff] at hw
  compare := by
    intro x hx z hz j w t hw _ _ _
    by_cases h : w = 1
    · simp [avg, h, Real.sqrt_nonneg]
    · norm_num [energy, h, max_le_iff] at hw

theorem inputs (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1/2) : LocalInput avg γ ℝ := by
  intro x _
  let S := ball x (1/4)
  refine ⟨S, ball_mem_nhds x (by norm_num), ⟨flatPatch S γ hγ hγ1⟩,
    (fun z => z.val), (fun _ => 0), ?_, ?_⟩
  · intro y z
    simp [Subtype.dist_eq]
  intro N _
  refine ⟨{
    small := ?_
    baseOpen := ?_
    separation := ?_
    slope := fun _ => 0
    L := 0
    hL := le_rfl
    slopeLip := by intros; simp
    cone := by intros; simp
  }⟩
  · intro y z
    have hy : dist (y : ℝ) x < 1 / 4 := y.property
    have hz : dist (z : ℝ) x < 1 / 4 := z.property
    exact (dist_triangle_right (y : ℝ) z x).trans (by linarith)
  · rw [Subtype.range_val]; exact isOpen_ball
  · intro y z
    simp only [Subtype.dist_eq]
    linarith [dist_nonneg (x := y.val) (y := z.val)]

/-- Nonempty regression case for every allowed exponent. The singular set is empty. -/
theorem flat_line (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1/2) :
    (∀ x ∈ reduced avg, GraphAt x γ ℝ) ∧
    IsOpen (reduced avg) ∧ μH[1] (reduced avg)ᶜ = 0 := by
  apply regularity_of_inputs (μ := (volume : Measure ℝ)) (d := 1) (K := 1) (inputs γ hγ hγ1)
    (by norm_num) (by simp)
  · simp [all_reduced]
  · simp [all_reduced]

#print axioms flat_line
end Flat

-- Actual polar averages, including radii where the measure charges a sphere.
namespace Atomic
open Maggi MeasureTheory Metric Set
open scoped Topology ENNReal

theorem reduced_singleton :
    reducedBoundary (Measure.dirac (0:ℝ)) (fun _ => (1:ℝ)) = {0} := by
  ext x
  constructor
  · intro hx
    by_contra hn
    have h0 : x ≠ 0 := hn
    have hr := dist_pos.mpr h0
    have hb := hx.1 (dist x 0) hr
    have hnot : (0:ℝ) ∉ ball x (dist x 0) := by simp [mem_ball, dist_comm]
    simp [Measure.dirac_apply, hnot] at hb
  intro hx
  have hx' : x = 0 := hx
  subst x
  have hs (r : ℝ) (hr : 0 < r) :
      (Measure.dirac (0:ℝ)) (ball 0 r) ≠ 0 := by
    simp [Measure.dirac_apply,mem_ball_self hr]
  refine ⟨hs,1,by norm_num,?_⟩
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (setAverage_const (hs r (mem_Ioi.mp hr)) (measure_ne_top _ _) (1:ℝ)).symm

#print axioms reduced_singleton
end Atomic
