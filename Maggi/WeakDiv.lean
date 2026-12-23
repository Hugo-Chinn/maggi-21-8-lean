import Maggi.Deform
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open ContinuousLinearMap
open scoped Convolution

variable [MeasurableSpace E] [BorelSpace E] {dx : Measure E} [dx.IsAddHaarMeasure]
  {Y : E → E} {D : E → ℝ}

def WeakDiv (dx : Measure E) (Y : E → E) (D : E → ℝ) : Prop :=
  ∀ k : E → ℝ, ContDiff ℝ 1 k →
    (∫ z, k z * D z ∂dx) = -(∫ z, fderiv ℝ k z (Y z) ∂dx)

def traceOp : EndR E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T : EndR E => LinearMap.trace ℝ E T.toLinearMap
    map_add' := fun T U => (LinearMap.trace ℝ E).map_add T.toLinearMap U.toLinearMap
    map_smul' := fun a T => (LinearMap.trace ℝ E).map_smul a T.toLinearMap }

def smoothen {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (dx : Measure E) (b : ContDiffBump (0:E)) (f : E → B) :=
  b.normed dx ⋆[lsmul ℝ ℝ, dx] f

theorem smoothen_c1 (b : ContDiffBump (0:E)) (hc : Continuous Y) :
    ContDiff ℝ 1 (smoothen dx b Y) := by
  rw [smoothen,← convolution_flip]
  exact b.hasCompactSupport_normed.contDiff_convolution_right _ hc.locallyIntegrable
    (b.contDiff_normed (n := 1))

theorem WeakDiv.mollify (hw : WeakDiv dx Y D) (hc : Continuous Y)
    (b : ContDiffBump (0:E)) (x : E) :
    traceOp (fderiv ℝ (smoothen dx b Y) x) = smoothen dx b D x := by
  let L := (lsmul ℝ ℝ (E := E)).flip
  let g := b.normed dx
  have cg : ContDiff ℝ 1 g := b.contDiff_normed (n := 1)
  have sg : HasCompactSupport g := b.hasCompactSupport_normed
  have dh := sg.hasFDerivAt_convolution_right (μ := dx) L hc.locallyIntegrable cg x
  have ii := (sg.fderiv ℝ).convolutionExists_right_of_continuous_left (precompR E L) hc
    (cg.continuous_fderiv le_rfl).locallyIntegrable (μ := dx) x
  let k := fun y => g (x-y)
  have ck : ContDiff ℝ 1 k := cg.comp (contDiff_const.sub contDiff_id)
  have he (y : E) : fderiv ℝ k y (Y y) = -(fderiv ℝ g (x-y) (Y y)) := by
    have hd := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    change fderiv ℝ (g ∘ fun z => x - _root_.id z) y (Y y) = _
    rw [((cg.differentiable le_rfl _).hasFDerivAt.comp y hd).fderiv]
    simp
  have eq := hw k ck
  simp_rw [he,integral_neg,neg_neg] at eq
  have step : smoothen dx b D x = ∫ y, k y * D y ∂dx := by
    rw [smoothen,convolution_eq_swap]
    rfl
  rw [step,eq,smoothen,← convolution_flip,dh.fderiv]
  unfold convolution
  rw [← traceOp.integral_comp_comm ii]
  apply integral_congr_ae
  filter_upwards with y
  exact rankTrace (fderiv ℝ g (x-y)) (Y y)

end Maggi.Water
