import Maggi.WeakGreen
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def divergence (Y : E → E) (y : E) := traceOp (fderiv ℝ Y y)
variable {Y X : E → E} {t : ℝ}

theorem div_cont (hc : ContDiff ℝ 1 Y) : Continuous (divergence Y) :=
  traceOp.continuous.comp (hc.continuous_fderiv le_rfl)

theorem div_supp : tsupport (divergence Y) ⊆ tsupport Y := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  exact hy (by simp [divergence,fderiv_of_not_mem_tsupport ℝ hn])

variable [MeasurableSpace E] [BorelSpace E] (dx : Measure E) [dx.IsAddHaarMeasure]

theorem div_zero (hc : ContDiff ℝ 1 Y) (hs : HasCompactSupport Y) :
    (∫ y, divergence Y y ∂dx) = 0 := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  let f := fun i => (b.coord i).toContinuousLinearMap ∘ Y
  have cp i : ContDiff ℝ 1 (f i) := (b.coord i).toContinuousLinearMap.contDiff.comp hc
  have cs i : HasCompactSupport (f i) := hs.comp_left (map_zero _)
  have eq (y : E) : divergence Y y = ∑ i, fderiv ℝ (f i) y (b i) := by
    change LinearMap.trace ℝ E (fderiv ℝ Y y).toLinearMap = _
    rw [LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [((b.coord i).toContinuousLinearMap.hasFDerivAt.comp y
      (hc.differentiable le_rfl y).hasFDerivAt).fderiv]
    simp [LinearMap.toMatrix_apply,Basis.coord_apply]
  have hi i : Integrable (fun y => fderiv ℝ (f i) y (b i)) dx := by
    have hh := (cp i).continuous_fderiv le_rfl
    exact (by fun_prop : Continuous (fun y => fderiv ℝ (f i) y (b i))).integrable_of_hasCompactSupport
      (((cs i).fderiv ℝ).comp_left (g := fun l : E →L[ℝ] ℝ => l (b i)) rfl)
  simp_rw [eq]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := dx)
    (f := fun _ => (1:ℝ)) (g := f i) (v := b i) (by simp) (by simpa using hi i)
    (by simpa using (cp i).continuous.integrable_of_hasCompactSupport (μ := dx) (cs i))
    (differentiable_const _) ((cp i).differentiable le_rfl)

theorem classical_weak (hc : ContDiff ℝ 1 Y) (hs : HasCompactSupport Y) :
    WeakDiv dx Y (divergence Y) := by
  intro k ck
  have eq (y : E) : divergence (fun u => k u • Y u) y =
      k y * divergence Y y + fderiv ℝ k y (Y y) := by
    unfold divergence
    rw [(((ck.differentiable le_rfl y).hasFDerivAt).smul
      (hc.differentiable le_rfl y).hasFDerivAt).fderiv,map_add,map_smul,smul_eq_mul]
    rw [show traceOp ((fderiv ℝ k y).smulRight (Y y)) = _ from rankTrace _ _]
  have h := div_zero dx (ck.smul hc) (hs.smul_left)
  have hi : Integrable (fun y => k y * divergence Y y) dx :=
    (ck.continuous.mul (div_cont hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hs.isCompact fun y hy => div_supp
        (subset_tsupport _ (by intro hz; exact hy (by simp [hz]))))
  have hj : Integrable (fun y => fderiv ℝ k y (Y y)) dx := by
    have hd := ck.continuous_fderiv le_rfl
    have hy := hc.continuous
    exact (by fun_prop : Continuous (fun y => fderiv ℝ k y (Y y))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hs.isCompact fun y hy =>
        subset_tsupport Y (by intro hz; exact hy (by simp [hz])))
  simp_rw [eq] at h
  rw [integral_add hi hj] at h
  exact eq_neg_of_add_eq_zero_left h

namespace Motion
variable (a : Motion X t)
def J (X : E → E) (t : ℝ) (y : E) := strain (fderiv ℝ X y) t
def pull (Y : E → E) (y : E) :=
  (J X t y).det • Ring.inverse (J X t y) (Y (a.e y))
def source (Y : E → E) (y : E) :=
  (J X t y).det * divergence Y (a.e y)

theorem change {S : Set E} (hs : MeasurableSet S) (g : E → ℝ) :
    (∫ y in a.e '' S, g y ∂dx) = ∫ y in S, (J X t y).det * g (a.e y) ∂dx := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul dx hs
    (fun y _ => (a.deriv y).hasFDerivWithinAt) a.e.injective.injOn]
  exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [abs_of_pos (a.pos y)]; rfl)

theorem all_change (g : E → ℝ) :
    (∫ y, g y ∂dx) = ∫ y, (J X t y).det * g (a.e y) ∂dx := by
  simpa [image_univ,a.e.surjective.range_eq] using a.change dx MeasurableSet.univ g

theorem piola (hc : ContDiff ℝ 1 Y) (hs : HasCompactSupport Y) :
    WeakDiv dx (a.pull Y) (a.source Y) := by
  intro k ck
  have h := classical_weak dx hc hs (k ∘ a.e.symm) (ck.comp a.inverse_smooth)
  rw [a.all_change dx (fun y => (k ∘ a.e.symm) y * divergence Y y),
    a.all_change dx (fun y => fderiv ℝ (k ∘ a.e.symm) y (Y y))] at h
  have hd (y : E) : fderiv ℝ (k ∘ a.e.symm) (a.e y) =
      (fderiv ℝ k y).comp (Ring.inverse (J X t y)) := by
    rw [((ck.differentiable le_rfl _).hasFDerivAt.comp _ (a.back (a.e y))).fderiv,
      a.e.symm_apply_apply]
    rfl
  simp only [Function.comp_apply,a.e.symm_apply_apply,hd,ContinuousLinearMap.comp_apply] at h
  simp only [source,pull,map_smul,smul_eq_mul]
  simpa only [mul_left_comm] using h

end Motion
end Maggi.Water
