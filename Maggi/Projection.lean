import Maggi.Slab

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable {F : Set E} {x v : E} {R e : ℝ}

omit [InnerProductSpace ℝ E] in
theorem crossing {T : Set E} (ht : IsPreconnected T)
    {a b : E} (ha : a ∈ T) (hb : b ∈ T) (hin : a ∈ closure F)
    (hout : b ∈ closure Fᶜ) : ∃ z ∈ T, z ∈ frontier F := by
  rw [frontier_eq_closure_inter_closure]
  exact isPreconnected_closed_iff.mp ht _ _ isClosed_closure isClosed_closure
    (fun y _ => sides F y) ⟨a,ha,hin⟩ ⟨b,hb,hout⟩

open scoped InnerProductSpace in
theorem coordinates [FiniteDimensional ℝ E] {m : ℕ} (dim : Module.finrank ℝ E = m+1)
    (hv : ‖v‖ = 1) :
    ∃ f : Frame v (EuclideanSpace ℝ (Fin m)), Function.Surjective f.P := by
  haveI hdim : Fact (Module.finrank ℝ E = m+1) := ⟨dim⟩
  let K := (Submodule.span ℝ {v})ᗮ
  have hK : Module.finrank ℝ K = m :=
    Submodule.finrank_orthogonal_span_singleton (by intro h; simp [h] at hv : v ≠ 0)
  let b := (stdOrthonormalBasis ℝ K).reindex (finCongr hK)
  let L : E →ₗ[ℝ] K := {
    toFun := fun y => ⟨y - ⟪v,y⟫ • v, by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
      ring⟩
    map_add' := by
      intro y z
      apply Subtype.ext
      change y+z - ⟪v,y+z⟫ • v = (y-⟪v,y⟫ • v)+(z-⟪v,z⟫ • v)
      rw [inner_add_right,add_smul]
      abel
    map_smul' := by
      intro a y
      apply Subtype.ext
      change a • y - ⟪v,a • y⟫ • v = a • (y-⟪v,y⟫ • v)
      rw [real_inner_smul_right,mul_smul,smul_sub] }
  let P := b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp L.toContinuousLinearMap
  have hs : ∀ y z, ⟪y,z⟫ = ⟪P y,P z⟫ + ⟪v,y⟫*⟪v,z⟫ := by
    intro y z
    change _ = ⟪b.repr (L y),b.repr (L z)⟫ + _
    rw [b.repr.inner_map_map]
    change _ = ⟪y-⟪v,y⟫ • v,z-⟪v,z⟫ • v⟫ + _
    rw [inner_sub_left,inner_sub_right,real_inner_smul_left,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,real_inner_comm y v]
    ring
  refine ⟨⟨P,hv,hs⟩,?_⟩
  intro q
  obtain ⟨u,hu⟩ := b.repr.surjective q
  have eq : L u = u := by
    apply Subtype.ext
    change u.val - ⟪v,u.val⟫ • v = u.val
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property,zero_smul,sub_zero]
  exact ⟨u.val,show b.repr (L u) = q by rw [eq,hu]⟩

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

theorem horizontal (f : Frame v B) (onto : Function.Surjective f.P) (q : B) :
    ∃ u, f.P u = q ∧ ⟪v,u⟫ = 0 ∧ ‖u‖ = ‖q‖ := by
  obtain ⟨a,rfl⟩ := onto q
  have h : f.P v = 0 := by
    have hh := f.pythagoras v
    rw [real_inner_self_eq_norm_sq,f.unit] at hh
    exact norm_eq_zero.mp (by nlinarith)
  let u := a-⟪v,a⟫ • v
  have eq : f.P u = f.P a := by simp [u,h]
  have hz : ⟪v,u⟫ = 0 := by
    unfold u
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,f.unit]
    ring
  have hp := f.pythagoras u
  rw [eq,hz] at hp
  exact ⟨u,eq,hz,by nlinarith [norm_nonneg u, norm_nonneg (f.P a)]⟩

/-- Every vertical fibre above the smaller disk crosses the boundary. -/
theorem Slab.cover (h : Slab F x R e v) (hR : 0 < R) (he : e < 1/4)
    (f : Frame v B) (onto : Function.Surjective f.P) (q : B) (hq : dist q (f.P x) < R/8) :
    ∃ y ∈ frontier F, dist y x < R/2 ∧ f.P y = q := by
  obtain ⟨u,hu,hv,hn⟩ := horizontal f onto (q-f.P x)
  have pv : f.P v = 0 := by
    have hh := f.pythagoras v
    rw [real_inner_self_eq_norm_sq,f.unit] at hh
    exact norm_eq_zero.mp (by nlinarith)
  let l := fun t : ℝ => x + (u+t • v)
  let I := Icc (-(R/4)) (R/4)
  have close (t : ℝ) (ht : t ∈ I) : dist (l t) x < R/2 := by
    rw [dist_eq_norm,show l t - x = u+t • v by unfold l; abel]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,f.unit,mul_one,Real.norm_eq_abs,hn]
    rw [dist_eq_norm] at hq
    linarith [abs_le.mpr (show -(R/4) ≤ t ∧ t ≤ R/4 from ht)]
  have cap (t : ℝ) (ht : t ∈ I) : l t ∈ closedBall x R :=
    mem_closedBall.mpr ((close t ht).le.trans (half_le_self hR.le))
  have height (t : ℝ) : ⟪v,l t-x⟫ = t := by
    simp [l,inner_add_right,hv,real_inner_smul_right,real_inner_self_eq_norm_sq,f.unit]
  have left : -(R/4) ∈ I := ⟨le_rfl,by linarith⟩
  have right : R/4 ∈ I := ⟨by linarith,le_rfl⟩
  have hin : l (-(R/4)) ∈ closure F := by
    refine (sides _ _).resolve_right fun hh => ?_
    have a := h.outside _ (cap _ left) hh
    rw [height] at a
    nlinarith
  have hout : l (R/4) ∈ closure Fᶜ := by
    refine (sides _ _).resolve_left fun hh => ?_
    have a := h.inside _ (cap _ right) hh
    rw [height] at a
    nlinarith
  have con : IsPreconnected (l '' I) :=
    isPreconnected_Icc.image _ (by unfold l; fun_prop : Continuous l).continuousOn
  obtain ⟨_,⟨t,ht,rfl⟩,hf⟩ := crossing con (mem_image_of_mem l left)
    (mem_image_of_mem l right) hin hout
  refine ⟨_,hf,close t ht,?_⟩
  simp only [l,map_add,hu,map_smul,pv,smul_zero,add_zero]
  abel

end Maggi.Water
