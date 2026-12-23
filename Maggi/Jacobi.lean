import Maggi.FlatBV
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev EndR (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

def strain (T : EndR E) (t : ℝ) : EndR E := 1 - t • T

theorem jacobi_zero (T : EndR E) :
    HasDerivAt (fun t => (strain T t).det) (-LinearMap.trace ℝ E T.toLinearMap) 0 := by
  let ι := Fin (Module.finrank ℝ E)
  let b : Basis ι ℝ E := (stdOrthonormalBasis ℝ E).toBasis
  let D : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ := {
    toMultilinearMap := b.det.toMultilinearMap
    cont := by
      change Continuous (fun x : ι → E => (b.toMatrix x).det)
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j) }
  let g := fun (t : ℝ) (i : ι) => strain T t (b i)
  have hg : HasDerivAt g (fun i => -(T (b i))) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [g,strain] using (((hasDerivAt_id' (0:ℝ)).smul_const (T (b i))).const_sub (b i))
  have he (t : ℝ) : D (g t) = (strain T t).det := by
    change b.det ((strain T t).toLinearMap ∘ b) = _
    rw [b.det_comp,b.det_self,mul_one]
  have h := (D.hasFDerivAt (g 0)).comp_hasDerivAt 0 hg
  rw [show D ∘ g = fun t => (strain T t).det from funext he,
    show g 0 = b by ext i; simp [g,strain],ContinuousMultilinearMap.linearDeriv_apply] at h
  convert h using 1
  rw [LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -LinearMap.toMatrix b b T.toLinearMap i i = b.det (Function.update b i (-T (b i)))
  rw [b.det_apply,b.toMatrix_update,b.toMatrix_self,← Matrix.cramer_apply,Matrix.cramer_one]
  simp [LinearMap.toMatrix_apply]

omit [FiniteDimensional ℝ E] in
theorem strain_deriv (T : EndR E) (t : ℝ) : HasDerivAt (strain T) (-T) t := by
  simpa [strain] using (((hasDerivAt_id' t).smul_const T).const_sub (1:EndR E))

def cof (T : EndR E) (t : ℝ) : EndR E :=
  (strain T t).det • ContinuousLinearMap.adjoint (Ring.inverse (strain T t))

theorem inv_zero (T : EndR E) :
    HasDerivAt (fun t => Ring.inverse (strain T t)) T 0 := by
  have h : HasFDerivAt Ring.inverse (-ContinuousLinearMap.id ℝ (EndR E)) (strain T 0) := by
    have hd := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (EndR E)ˣ)
    convert hd using 1
    simp [strain]
  simpa [Function.comp_def] using h.comp_hasDerivAt 0 (strain_deriv T 0)

omit [FiniteDimensional ℝ E] in
theorem det_one : (1 : EndR E).det = 1 := map_one (LinearMap.det : Module.End ℝ E →* ℝ)
theorem adj_one : ContinuousLinearMap.adjoint (1 : EndR E) = 1 := by
  change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ E) = _
  rw [ContinuousLinearMap.adjoint_id]
  rfl

theorem surface_zero (T : EndR E) (n : E) (hn : ‖n‖ = 1) :
    HasDerivAt (fun t => ‖cof T t n‖) (-divP n T) 0 := by
  have ha := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (inv_zero T)
  have hh := ((jacobi_zero T).smul ha).clm_apply (hasDerivAt_const (0:ℝ) n)
  have hg : HasDerivAt (fun t => cof T t n)
      ((-LinearMap.trace ℝ E T.toLinearMap) • n + ContinuousLinearMap.adjoint T n) 0 := by
    simpa [Function.comp_def,cof,strain,det_one,adj_one,add_comm] using hh
  have hz : cof T 0 n = n := by simp [cof,strain,det_one,adj_one]
  have hr := hg.norm_sq.sqrt (by rw [hz,hn]; norm_num)
  simp only [Real.sqrt_sq (norm_nonneg _),hz,hn,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,ContinuousLinearMap.adjoint_inner_right] at hr
  convert hr using 1
  unfold divP
  rw [real_inner_comm (T n) n,one_pow,Real.sqrt_one]
  ring

end Maggi.Water
