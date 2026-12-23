import Maggi.Balance

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped TensorProduct

private theorem deriv_cube (s : ℝ) :
    HasDerivAt (fun q : ℝ => max q 0 ^ 3 / 6) (max s 0 ^ 2 / 2) s := by
  have eq : (fun q : ℝ => max q 0 ^ 3 / 6) =
      fun q : ℝ => (max q 0 ^ 2)*q/6 := by
    funext q
    rcases le_total q 0 with h | h
    · simp [max_eq_right h]
    rw [max_eq_left h]; ring
  rw [eq]
  convert ((deriv_pos_square s).mul (hasDerivAt_id' s)).div_const 6 using 1
  rcases le_total s 0 with h | h
  · simp [max_eq_right h]
  rw [max_eq_left h]; ring

def probe (t c : ℝ) (b y : E) :=
  ((c+⟪b,y⟫)*cutoff t y ^ 2) • y + (cutoff t y ^ 3 / 6) • b

theorem probe_c1 (t c : ℝ) (b : E) : ContDiff ℝ 1 (probe t c b) := by
  have h₁ : ContDiff ℝ 1 (fun q : ℝ => max q 0 ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun q => (deriv_pos_square q).differentiableAt,?_⟩
    rw [show deriv (fun q : ℝ => max q 0 ^ 2) = fun q => 2*max q 0 from
      funext fun q => (deriv_pos_square q).deriv]
    fun_prop
  have h₂ : ContDiff ℝ 1 (fun q : ℝ => max q 0 ^ 3 / 6) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun q => (deriv_cube q).differentiableAt,?_⟩
    rw [show deriv (fun q : ℝ => max q 0 ^ 3 / 6) = fun q => max q 0 ^ 2 / 2 from
      funext fun q => (deriv_cube q).deriv]
    fun_prop
  have h : ContDiff ℝ 1 (fun y : E => t^2/4-‖y‖^2) :=
    contDiff_const.sub (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)
  have hb : ContDiff ℝ 1 (fun y : E => c+⟪b,y⟫) :=
    contDiff_const.add (contDiff_const.inner ℝ contDiff_id)
  exact ((hb.mul (h₁.comp h)).smul contDiff_id).add ((h₂.comp h).smul contDiff_const)

theorem probe_zero {t : ℝ} {y : E} (c : ℝ) (b : E) (ht : 0 ≤ t) (hy : t/2 ≤ ‖y‖) :
    probe t c b y = 0 := by
  have h : t^2/4-‖y‖^2 ≤ 0 := by nlinarith
  simp [probe,cutoff,max_eq_right h]

theorem probe_le {t c : ℝ} {b y : E} (ht : 0 < t) (ht' : t < 1)
    (hf : c+⟪b,y⟫ ∈ Icc (0:ℝ) 2) :
    ‖probe t c b y‖ ≤ (1+‖b‖)*t^5 := by
  rcases le_total (t/2) ‖y‖ with h | h
  · rw [probe_zero c b ht.le h,norm_zero]; positivity
  have hL : cutoff t y ≤ t^2/4 := max_le (by nlinarith) (by positivity)
  have hp : 0 ≤ cutoff t y := le_max_right _ _
  have hf' := show 0 ≤ c+⟪b,y⟫ from hf.1
  unfold probe
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have H : (c+⟪b,y⟫)*cutoff t y^2*‖y‖ ≤ 2*(t^2/4)^2*(t/2) :=
    mul_le_mul (mul_le_mul hf.2 (pow_le_pow_left₀ hp hL _) (by positivity)
      (by norm_num)) h (norm_nonneg _) (by positivity)
  have J : cutoff t y ^ 3 / 6 ≤ t^5 := by
    linarith [pow_le_pow_left₀ hp hL 3, mul_le_of_le_one_right (show 0 ≤ t^5 by positivity) ht'.le,
      show 0 ≤ t^5 by positivity]
  linarith only [H,mul_le_mul_of_nonneg_right J (norm_nonneg b),show 0 ≤ t^5 by positivity]

variable [FiniteDimensional ℝ E]

def divP (n : E) (T : E →L[ℝ] E) := LinearMap.trace ℝ E T.toLinearMap - ⟪n,T n⟫

theorem rankTrace (l : E →L[ℝ] ℝ) (x : E) :
    LinearMap.trace ℝ E (l.smulRight x).toLinearMap = l x := by
  have eq : (l.smulRight x).toLinearMap = dualTensorHom ℝ E E (l.toLinearMap ⊗ₜ[ℝ] x) := by
    ext y
    rw [dualTensorHom_apply]
    rfl
  rw [eq,LinearMap.trace_eq_contract_apply,contractLeft_apply]
  rfl

private theorem split_div {m : ℕ} (dim : Module.finrank ℝ E = m+1)
    (n : E) (hn : ‖n‖ = 1) (a : ℝ) (l k : E →L[ℝ] ℝ) (x b : E) :
    divP n (a • ContinuousLinearMap.id ℝ E + l.smulRight x + k.smulRight b) =
      m*a + (l x - l n*⟪n,x⟫) + (k b - k n*⟪n,b⟫) := by
  unfold divP
  change LinearMap.trace ℝ E
    (a • LinearMap.id + (l.smulRight x).toLinearMap + (k.smulRight b).toLinearMap) - _ = _
  rw [map_add,map_add,map_smul,LinearMap.trace_id,dim,rankTrace,rankTrace,smul_eq_mul]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hn,Nat.cast_add,Nat.cast_one]
  ring

set_option maxHeartbeats 900000 in
theorem probe_div {m : ℕ} (dim : Module.finrank ℝ E = m+1) (n : E) (hn : ‖n‖ = 1)
    (t c : ℝ) (b y : E) :
    divP n (fderiv ℝ (probe t c b) y) =
      (c+⟪b,y⟫)*((m:ℝ)*cutoff t y^2-4*cutoff t y*(‖y‖^2-⟪n,y⟫^2)) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.const_sub (t^2/4)
  have l := (deriv_pos_square _).comp_hasFDerivAt y h
  have k := (deriv_cube _).comp_hasFDerivAt y h
  have a := ((innerSL ℝ b).hasFDerivAt (x := y)).const_add c
  have d := (((a.mul l).smul (hasFDerivAt_id (𝕜 := ℝ) y)).add (k.smul_const b)).fderiv
  unfold probe
  erw [d,split_div dim n hn]
  simp only [Function.comp_apply,id_eq,cutoff,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
    innerSL_apply,real_inner_self_eq_norm_sq, nsmul_eq_mul,Nat.cast_ofNat]
  rw [real_inner_comm y n,real_inner_comm b n,real_inner_comm y b]
  ring

end Maggi.Water
