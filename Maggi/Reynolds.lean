import Maggi.ImageBV
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : E → E} {t : ℝ} {f : E → ℝ}

theorem jacobi (T : EndR E) (hu : IsUnit (strain T t)) :
    HasDerivAt (fun s => (strain T s).det)
      (-traceOp (T * Ring.inverse (strain T t)) * (strain T t).det) t := by
  let W := T * Ring.inverse (strain T t)
  have fact (s : ℝ) : strain T s = strain W (s-t) * strain T t := by
    have he : W * strain T t = T := by
      unfold W
      rw [mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]
    change _ = (1 - (s-t) • W) * _
    rw [sub_mul,one_mul,show (s-t) • W * strain T t = (s-t) • (W * strain T t) by rfl,he,strain,strain,sub_smul]
    abel
  have hd := ((jacobi_zero W).comp_of_eq t ((hasDerivAt_id' t).sub_const t)
    (sub_self t).symm).mul_const (strain T t).det
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards with s
  change (strain T s).det = (strain W (s-t)).det * (strain T t).det
  rw [fact s]
  exact map_mul (LinearMap.det : Module.End ℝ E →* ℝ) _ _

namespace Motion
variable (a : Motion X t)

def speed (f : E → ℝ) (y : E) := f y • X (a.e.symm y)

def sample (X : E → E) (f : E → ℝ) (s : ℝ) (y : E) :=
  (J X s y).det * f (flow X s y)

def rateAt (X : E → E) (f : E → ℝ) (s : ℝ) (y : E) :=
  -(J X s y).det * (f (flow X s y) * traceOp (fderiv ℝ X y * Ring.inverse (J X s y)) +
    fderiv ℝ f (flow X s y) (X y))

include a in
theorem sample_diff (hc : ContDiff ℝ 1 f) (y : E) :
    HasDerivAt (fun s => sample X f s y) (rateAt X f t y) t := by
  have hd : HasDerivAt (fun s => flow X s y) (-(X y)) t := by
    simpa [flow] using ((hasDerivAt_id' t).smul_const (X y)).const_sub y
  have h := (jacobi _ (a.unit y)).mul
    ((hc.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t hd)
  convert h using 1
  unfold rateAt J
  simp only [Function.comp_apply,map_neg]
  ring

theorem speed_div (hc : ContDiff ℝ 1 f) (y : E) :
    rateAt X f t y = -((J X t y).det * divergence (a.speed f) (a.e y)) := by
  have hv := (a.smooth.differentiable le_rfl _).hasFDerivAt.comp _ (a.back (a.e y))
  have eq := ((hc.differentiable le_rfl _).hasFDerivAt.smul hv).fderiv
  change _ = -(_ * traceOp (fderiv ℝ (fun z => f z • (X ∘ a.e.symm) z) (a.e y)))
  rw [eq,map_add,map_smul,smul_eq_mul,Function.comp_apply,a.e.symm_apply_apply]
  rw [show traceOp ((fderiv ℝ f (a.e y)).smulRight (X y)) = _ from rankTrace _ _]
  rw [a.eq,rateAt,neg_mul]
  rfl

theorem speed_support (f : E → ℝ) (hs : HasCompactSupport X) :
    tsupport (a.speed f) ⊆ tsupport X := by
  have h : tsupport (a.speed f) ⊆ a.e.symm ⁻¹' tsupport X := by
    refine closure_minimal ?_ (hs.isCompact.isClosed.preimage a.e.symm.continuous)
    intro y hy
    exact subset_tsupport _ (by intro hz; exact hy (by simp [speed,hz]))
  intro y hy
  have hh : a.e (a.e.symm y) ∈ tsupport X :=
    (a.preimage (Subset.refl (tsupport X))).symm.subset (h hy)
  simpa using hh

end Motion
end Maggi.Water
