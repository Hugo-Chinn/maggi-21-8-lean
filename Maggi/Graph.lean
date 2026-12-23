import Maggi.Zoom
import Maggi.Projection

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  {F A : Set E} {x v : E} {R e a γ L : ℝ}

omit [InnerProductSpace ℝ B] in
private theorem vanishes (x : B) {γ : ℝ} (hg : 0 < γ) (C : ℝ) :
    Tendsto (fun y => C * dist y x ^ γ) (𝓝 x) (𝓝 0) := by
  have hh : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp tendsto_id
  simpa [Function.comp_def,Real.zero_rpow hg.ne'] using
    (((Real.continuousAt_rpow_const 0 γ (Or.inr hg.le)).tendsto.comp hh).const_mul C)

/-- A first order bound on all chords yields a genuine Fréchet derivative. -/
theorem graph_of_bounds {Y : Type*} [Nonempty Y] (P : Y → B) (H : Y → ℝ)
    (J : Y → B →L[ℝ] ℝ) (hop : IsOpen (range P)) (unique : Function.Injective P)
    {C : ℝ} (hC : 0 ≤ C) (hg : 0 < γ)
    (data : ∀ y z, dist (J y) (J z) ≤ C * dist (P z) (P y) ^ γ ∧
      ‖H z - H y - J y (P z - P y)‖ ≤ C * dist (P z) (P y) ^ γ * ‖P z - P y‖) :
    ∃ u : B → ℝ, (∀ y, u (P y) = H y) ∧ GraphRegular u (range P) γ := by
  let f := Function.invFun P
  have hf := fun (x : B) (hx : x ∈ range P) => Function.invFun_eq hx
  let u := H ∘ f
  have du (x : B) (hx : x ∈ range P) : HasFDerivAt u (J (f x)) x := by
    rw [HasFDerivAt,hasFDerivAtFilter_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [hop.mem_nhds hx,(vanishes x hg C).eventually_lt_const hδ] with y hy he
    have hr := (data (f x) (f y)).2
    unfold f at hr
    rw [hf x hx,hf y hy] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))
  have hh (x : B) (hx : x ∈ range P) (y : B) (hy : y ∈ range P) :
      dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ C * dist x y ^ γ := by
    rw [(du x hx).fderiv,(du y hy).fderiv,dist_comm x y]
    have hd := (data (f x) (f y)).1
    unfold f at hd
    rwa [hf x hx,hf y hy] at hd
  refine ⟨u,fun y => congrArg H (Function.leftInverse_invFun unique y),?_,C,hC,hh⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen hop]
  refine ⟨fun y hy => (du y hy).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  intro y hy
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds (vanishes y hg C))
    (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.mono self_mem_nhdsWithin fun z hz => hh z hz y hy)

/-- A uniform family of oriented approximations on a ball. -/
structure Field (F : Set E) (x v : E) (R γ : ℝ) where
  N : E → E
  C : ℝ
  hC : 0 ≤ C
  init : Slab F x (R/2) (1/8) v
  unit : ∀ y ∈ ball x (R/2) ∩ frontier F, ‖N y‖ = 1
  near : ∀ y ∈ ball x (R/2) ∩ frontier F, dist (N y) v ≤ 1/4
  pair : ∀ y ∈ ball x (R/2) ∩ frontier F, ∀ z ∈ ball x (R/2) ∩ frontier F,
    dist y z ≤ R/2 →
    dist (N y) (N z) ≤ C*dist y z^γ ∧ |⟪v,z-y⟫| ≤ dist y z / 2 ∧
      |⟪N y,z-y⟫| ≤ C*dist y z^γ*dist y z

theorem field_of_tracks (N : E → E) (hR : 0 < R) (hg : 0 < γ)
    (ha : 0 < a) (ha1 : a < 1) (he : 0 ≤ e) (hL : 0 ≤ L)
    (small : K a e L ≤ 1/4)
    (init : Slab F x (R/2) (1/8) v)
    (all : ∀ y ∈ ball x (R/2) ∩ frontier F,
      dist v (N y) ≤ L ∧ Track F y (N y) R e a (a^γ) L) :
    ∃ g : Field F x v R γ, g.N = N := by
  let C := K a e L * (2/R)^γ / a^γ
  have hC : 0 ≤ C := by unfold C K; positivity
  have near (y : E) (hy : y ∈ ball x (R/2) ∩ frontier F) : dist (N y) v ≤ 1/4 := by
    rw [dist_comm]
    refine (all y hy).1.trans (le_trans ?_ small)
    unfold K
    linarith [show 0 ≤ 2*e/a by positivity]
  refine ⟨⟨N,C,hC,init,fun y hy => (all y hy).2.1,near,?_⟩,rfl⟩
  intro y hy z hz hd
  by_cases h : y = z
  · subst z; simp [Real.zero_rpow hg.ne']
  obtain ⟨b,hb,hb',hh,ht⟩ := (all y hy).2.pair (all z hz).2 hz.2 hR ha ha1 he hL hg hd h
  refine ⟨hh.trans hb',?_,ht.trans (mul_le_mul_of_nonneg_right hb' dist_nonneg)⟩
  have hdiff := abs_real_inner_le_norm (N y-v) (z-y)
  rw [inner_sub_left,← dist_eq_norm,← dist_eq_norm,dist_comm z y] at hdiff
  have h₁ := hdiff.trans (mul_le_mul_of_nonneg_right (near y hy) dist_nonneg)
  have h₂ := ht.trans (mul_le_mul_of_nonneg_right (hb.trans small) dist_nonneg)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

namespace Field
variable (g : Field F x v R γ) (f : Frame v B)
include g

theorem bounds (hg : 0 < γ)
    {y z : E} (hy : y ∈ ball x (R/2) ∩ frontier F) (hz : z ∈ ball x (R/2) ∩ frontier F)
    (hd : dist y z ≤ R/2) :
    dist y z ≤ 2 * dist (f.P z) (f.P y) ∧
    dist (f.slope (g.N y)) (f.slope (g.N z)) ≤
      6*(g.C*2^γ)*dist (f.P z) (f.P y)^γ ∧
    ‖⟪v,z⟫-⟪v,y⟫-f.slope (g.N y) (f.P z-f.P y)‖ ≤
      6*(g.C*2^γ)*dist (f.P z) (f.P y)^γ * ‖f.P z-f.P y‖ := by
  obtain ⟨hh,hv,ht⟩ := g.pair y hy z hz hd
  have sep : dist y z ≤ 2 * dist (f.P z) (f.P y) := by
    have hp := f.pythagoras (z-y)
    rw [map_sub,← dist_eq_norm,← dist_eq_norm,dist_comm z y] at hp
    have hs := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at hs
    exact le_of_sq_le_sq (by nlinarith [sq_nonneg (dist y z)]) (by positivity)
  have hy' := f.vertical ((g.near y hy).trans (by norm_num : (1:ℝ)/4 ≤ 1/2))
  have hz' := f.vertical ((g.near z hz).trans (by norm_num : (1:ℝ)/4 ≤ 1/2))
  have hc := g.hC
  have hpow : g.C*dist y z^γ ≤ g.C*2^γ*dist (f.P z) (f.P y)^γ := by
    rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) dist_nonneg]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg sep hg.le) hc
  refine ⟨sep,?_,?_⟩
  · rw [mul_assoc 6]
    exact (f.slope_lip hy' hz' (g.unit z hz)).trans
      (mul_le_mul_of_nonneg_left (hh.trans hpow) (by norm_num))
  have eq : ⟪v,g.N y⟫ * (⟪v,z⟫-⟪v,y⟫-f.slope (g.N y) (f.P z-f.P y)) =
      ⟪g.N y,z-y⟫ := by
    rw [← map_sub,← inner_sub_right,mul_sub,f.slope_eq hy',f.split (g.N y)]
    ring
  have hu := (congrArg abs eq).le.trans
    (ht.trans (mul_le_mul hpow sep dist_nonneg (by positivity)))
  rw [abs_mul,abs_of_pos (show 0 < ⟪v,g.N y⟫ by linarith)] at hu
  rw [Real.norm_eq_abs,← dist_eq_norm]
  have hl := mul_le_mul_of_nonneg_right hy'
    (abs_nonneg (⟪v,z⟫-⟪v,y⟫-f.slope (g.N y) (f.P z-f.P y)))
  linarith only [hu,hl,show 0 ≤ g.C*2^γ*dist (f.P z) (f.P y)^γ*dist (f.P z) (f.P y) by positivity]

set_option maxHeartbeats 600000 in
theorem graph (hR : 0 < R) (hg : 0 < γ) (ha : ball x R ⊆ A)
    (hx : x ∈ A ∩ frontier F) (onto : Function.Surjective f.P) :
    AdaptedGraph (S := A ∩ frontier F) ⟨x,hx⟩ v γ B := by
  let D := A ∩ frontier F
  let T : Set D := {y | dist y.val x < R/4 ∧ dist (f.P y.val) (f.P x) < (R/2)/8}
  have ht : T ∈ 𝓝 (⟨x,hx⟩ : D) := by
    apply mem_of_superset (ball_mem_nhds _ (by positivity : 0 < (R/2)/8))
    intro y hy
    have hd : dist y.val x < (R/2)/8 := hy
    refine ⟨by linarith,lt_of_le_of_lt ?_ hd⟩
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact f.proj _
  let P := fun y : T => f.P y.val.val
  let H := fun y : T => ⟪v,y.val.val⟫
  let J := fun y : T => f.slope (g.N y.val.val)
  have hop : range P = ball (f.P x) ((R/2)/8) := by
    ext q
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property.2
    intro hq
    obtain ⟨y,hy,hd,eq⟩ := g.init.cover (half_pos hR) (by norm_num) f onto q hq
    have hyD : y ∈ D := ⟨ha (mem_ball.mpr (by linarith)),hy⟩
    exact ⟨⟨⟨y,hyD⟩,show dist y x < R/4 ∧ dist (f.P y) (f.P x) < (R/2)/8 from
      ⟨by linarith,by rw [eq]; exact hq⟩⟩,eq⟩
  have op : IsOpen (range P) := hop.symm ▸ isOpen_ball
  have ins (y : T) : y.val.val ∈ ball x (R/2) ∩ frontier F :=
    ⟨mem_ball.mpr (by linarith [y.property.1]),y.val.property.2⟩
  have hd (y z : T) : dist y.val.val z.val.val ≤ R/2 :=
    (dist_triangle_right _ _ x).trans (by linarith [y.property.1,z.property.1])
  have uniq : Function.Injective P := by
    intro y z hyz
    have sep : dist y.val.val z.val.val ≤ 2*dist (P z) (P y) :=
      (g.bounds f hg (ins y) (ins z) (hd y z)).1
    rw [hyz,dist_self,mul_zero] at sep
    exact Subtype.ext (Subtype.ext (dist_le_zero.mp sep))
  haveI : Nonempty T := ⟨⟨_,mem_of_mem_nhds ht⟩⟩
  have hc := g.hC
  obtain ⟨u,hu,hreg⟩ := graph_of_bounds P H J op uniq
    (by positivity : 0 ≤ 6*(g.C*2^γ)) hg
    (fun y z => (g.bounds f hg (ins y) (ins z) (hd y z)).2)
  exact ⟨T,ht,f,u,op,hu,hreg⟩

end Field
end Maggi.Water
