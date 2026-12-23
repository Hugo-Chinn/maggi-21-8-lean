import Maggi.FromGlue
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Calculus.Rademacher
open Set MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal CompactlySupported
noncomputable section
namespace Maggi.Water


theorem dominated_lift {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (i : V →ₗ[ℝ] W) (T : V →ₗ[ℝ] ℝ) (p : W → ℝ)
    (hom : ∀ c : ℝ, 0 < c → ∀ x, p (c • x) = c * p x)
    (add : ∀ x y, p (x+y) ≤ p x + p y) (bound : ∀ x, T x ≤ p (i x)) :
    ∃ g : W →ₗ[ℝ] ℝ, (∀ x, g (i x) = T x) ∧ ∀ w, g w ≤ p w := by
  obtain ⟨s,hs⟩ := i.rangeRestrict.exists_rightInverse_of_surjective i.range_rangeRestrict
  have es (x : LinearMap.range i) : i (s x) = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun hs x)
  obtain ⟨g,hg,hp⟩ := exists_extension_of_le_sublinear ⟨LinearMap.range i,T.comp s⟩ p hom add
    (fun x => (bound (s x)).trans_eq (congrArg p (es x)))
  refine ⟨g,fun x => ?_,hp⟩
  change g (i.rangeRestrict x).val = _
  rw [hg]
  change T (s (i.rangeRestrict x)) = _
  have hz : p 0 = 0 := by have h := hom 2 (by norm_num) 0; rw [smul_zero] at h; linarith
  have eq (a b : V) (h : i a = i b) : T a ≤ T b := by
    have q := bound (a-b)
    rwa [map_sub,map_sub,h,sub_self,hz,sub_nonpos] at q
  exact le_antisymm (eq _ _ (es _)) (eq _ _ (es (i.rangeRestrict x)).symm)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def capFun (u : C(K,E) × C(K,ℝ)) : C(K,ℝ) :=
  ⟨fun x => max (‖u.1 x‖ + u.2 x) 0,by fun_prop⟩

omit [NormedSpace ℝ E] in
theorem cap_le {u : C(K,E) × C(K,ℝ)} {b : ℝ} (hb : 0 ≤ b) :
    ‖capFun u‖ ≤ b ↔ ∀ x, ‖u.1 x‖ + u.2 x ≤ b := by
  rw [ContinuousMap.norm_le _ hb]
  simp [capFun,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ (0:ℝ)),hb]

omit [NormedSpace ℝ E] in
theorem le_cap (u : C(K,E) × C(K,ℝ)) (x : K) :
    ‖u.1 x‖ + u.2 x ≤ ‖capFun u‖ := (cap_le (norm_nonneg _)).mp le_rfl x

theorem cap_smul (c : ℝ) (hc : 0 < c) (u : C(K,E) × C(K,ℝ)) :
    ‖capFun (c • u)‖ = c * ‖capFun u‖ := by
  have q (x : K) : ‖(c • u).1 x‖ + (c • u).2 x = c * (‖u.1 x‖ + u.2 x) := by
    simp [norm_smul,abs_of_pos hc,mul_add]
  apply le_antisymm
  · apply (cap_le (by positivity)).mpr
    intro x
    rw [q]
    exact mul_le_mul_of_nonneg_left (le_cap _ _) hc.le
  rw [← le_div_iff₀' hc,cap_le (by positivity)]
  intro x
  rw [le_div_iff₀' hc,← q]
  exact le_cap _ _

omit [NormedSpace ℝ E] in
theorem cap_add (u v : C(K,E) × C(K,ℝ)) :
    ‖capFun (u+v)‖ ≤ ‖capFun u‖ + ‖capFun v‖ := by
  apply (cap_le (by positivity)).mpr
  intro x
  change ‖u.1 x + v.1 x‖ + (u.2 x + v.2 x) ≤ _
  linarith [norm_add_le (u.1 x) (v.1 x),le_cap u x,le_cap v x]

end Maggi.Water
