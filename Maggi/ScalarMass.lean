import Maggi.Dominate
open Set MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal CompactlySupported
noncomputable section
namespace Maggi.Water


variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
  [BorelSpace K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalar_mass {V : Type*} [AddCommGroup V] [Module ℝ V]
    (i : V →ₗ[ℝ] C(K,E)) (T : V →ₗ[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ v b, 0 ≤ b → (∀ x, ‖i v x‖ ≤ b) → T v ≤ C*b) :
    ∃ μ : Measure K, IsFiniteMeasure μ ∧ μ.real univ ≤ C ∧
      ∀ v, T v ≤ ∫ x, ‖i v x‖ ∂μ := by
  let j : V →ₗ[ℝ] C(K,E) × C(K,ℝ) := i.prod 0
  obtain ⟨g,hg,bd⟩ := dominated_lift j T (fun u => C * ‖capFun u‖)
    (fun c h u => by dsimp only; rw [cap_smul c h u,mul_left_comm])
    (fun u v => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (cap_add _ _) hc)
    (fun v => hb v _ (norm_nonneg _) (fun x => by simpa [j] using le_cap (j v) x))
  have ub (u : C(K,E) × C(K,ℝ)) (b : ℝ) (hh : 0 ≤ b)
      (h : ∀ x, ‖u.1 x‖ + u.2 x ≤ b) : g u ≤ C*b :=
    (bd u).trans (mul_le_mul_of_nonneg_left ((cap_le hh).mpr h) hc)
  let l : C_c(K,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => g (0,f.toContinuousMap)
      map_add' := fun f h => by
        simpa using map_add g (0,f.toContinuousMap) (0,h.toContinuousMap)
      map_smul' := fun c f => by simpa using map_smul g c (0,f.toContinuousMap) }
  have pos (f : C_c(K,ℝ)) (hf : 0 ≤ f) : 0 ≤ l f := by
    have h := ub (-(0,f.toContinuousMap)) 0 le_rfl (fun x => by
      change ‖-(0:E)‖ + -f x ≤ 0
      simpa using hf x)
    rw [map_neg,mul_zero,neg_nonpos] at h
    exact h
  let μ := RealRMK.rieszMeasure pos
  haveI : IsFiniteMeasure μ := by
    let f : C_c(K,ℝ) := ⟨ContinuousMap.const K 1,HasCompactSupport.of_compactSpace _⟩
    exact ⟨(RealRMK.rieszMeasure_le_of_eq_one pos (f := f) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)).trans_lt ENNReal.ofReal_lt_top⟩
  have step (f : C(K,ℝ)) : (∫ x, f x ∂μ) = g (0,f) :=
    RealRMK.integral_rieszMeasure pos ⟨f,HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ,inferInstance,?_,?_⟩
  · have h := ub (0,ContinuousMap.const K (1:ℝ)) 1 zero_le_one (by simp)
    rw [← step,show (⇑(ContinuousMap.const K (1:ℝ))) = fun _ => 1 from rfl,
      integral_const,smul_eq_mul,mul_one,mul_one] at h
    exact h
  intro v
  let f : C(K,ℝ) := ⟨fun x => ‖i v x‖,by fun_prop⟩
  have h := ub (j v - (0,f)) 0 le_rfl (by simp [f,j])
  rw [map_sub,hg,mul_zero,sub_nonpos,← step] at h
  exact h

end Maggi.Water
