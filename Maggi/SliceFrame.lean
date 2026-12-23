import Maggi.Foundation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {dx : Measure E} [dx.IsAddHaarMeasure]
  {m : ℕ} {v z : E} {A : Set E}

abbrev Base (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev productVol (m : ℕ) : Measure (Base m × ℝ) := volume.prod volume

structure Split (v : E) (m : ℕ) where
  e : E ≃L[ℝ] (Base m × ℝ)
  axis : ∀ y, (e y).2 = ⟪v,y⟫
  norm : ∀ y, ‖y‖^2 = ‖(e y).1‖^2 + (e y).2^2

omit [MeasurableSpace E] [BorelSpace E] in
theorem split_exists (dim : Module.finrank ℝ E = m+1) (hv : ‖v‖ = 1) :
    Nonempty (Split v m) := by
  obtain ⟨f,onto⟩ := coordinates dim hv
  let T := f.P.toLinearMap.prod (innerSL ℝ v).toLinearMap
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have hp : f.P y = 0 := congrArg Prod.fst hy
    have ht : ⟪v,y⟫ = 0 := congrArg Prod.snd hy
    have h := f.pythagoras y
    simp [hp,ht] at h
    exact h
  have sur : Function.Surjective T := by
    rintro ⟨q,t⟩
    obtain ⟨y,hy,he,_⟩ := horizontal f onto q
    have hz : f.P v = 0 := by
      have h := f.pythagoras v
      rw [real_inner_self_eq_norm_sq,hv] at h
      exact norm_eq_zero.mp (by nlinarith)
    refine ⟨y+t • v,Prod.ext ?_ ?_⟩
    · change f.P (y+t • v) = q
      simp [hy,hz]
    change ⟪v,y+t • v⟫ = t
    simp [inner_add_right,he,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
  exact ⟨⟨(LinearEquiv.ofBijective T ⟨inj,sur⟩).toContinuousLinearEquiv,
    fun _ => rfl, f.pythagoras⟩⟩

def diskVol (m : ℕ) : Set (Base m × ℝ) := {p | ‖p.1‖^2 + p.2^2 < 1}

def scale (dx : Measure E) (m : ℕ) :=
  dx.real (ball 0 1) / (productVol m).real (diskVol m)

namespace Split
variable (s : Split v m)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_in (q : Base m) (t : ℝ) :
    ‖s.e.symm (q,t)‖^2 = ‖q‖^2 + t^2 := by
  simpa using s.norm (s.e.symm (q,t))

omit [FiniteDimensional ℝ E] in
theorem image_haar : (dx.map s.e).IsAddHaarMeasure :=
  dx.isAddHaarMeasure_map s.e.toLinearEquiv.toLinearMap.toAddMonoidHom s.e.continuous
    s.e.surjective s.e.toHomeomorph.isClosedEmbedding.tendsto_cocompact

def factor (s : Split v m) (dx : Measure E) [dx.IsAddHaarMeasure] : ℝ≥0 := by
  haveI := s.image_haar (dx := dx)
  exact (dx.map s.e).addHaarScalarFactor (productVol m)

theorem product_eq : dx.map s.e = s.factor dx • productVol m ∧
    0 < (s.factor dx : ℝ) ∧ (s.factor dx : ℝ) = scale dx m := by
  haveI hi : (dx.map s.e).IsAddHaarMeasure :=
    dx.isAddHaarMeasure_map s.e.toLinearEquiv.toLinearMap.toAddMonoidHom s.e.continuous
      s.e.surjective s.e.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  have eq : dx.map s.e = s.factor dx • productVol m :=
    Measure.isAddLeftInvariant_eq_smul (dx.map s.e) (productVol m)
  have hp : 0 < (s.factor dx : ℝ) := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (dx.map s.e) (productVol m)
  refine ⟨eq,hp,?_⟩
  have hm : MeasurableSet (diskVol m) :=
    (isOpen_lt (by fun_prop : Continuous (fun p : Base m × ℝ => ‖p.1‖^2+p.2^2))
      continuous_const).measurableSet
  have pre : s.e ⁻¹' diskVol m = ball 0 1 := by
    ext y
    change ‖(s.e y).1‖^2 + (s.e y).2^2 < 1 ↔ _
    rw [← s.norm,mem_ball,dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg y]
  have h : dx.real (ball 0 1) = (s.factor dx : ℝ)*(productVol m).real (diskVol m) := by
    rw [← measureReal_nnreal_smul_apply,← eq,measureReal_def,measureReal_def,Measure.map_apply
      s.e.continuous.measurable hm,pre]
  have hn : (productVol m).real (diskVol m) ≠ 0 := by
    intro hz
    have ht : 0 < dx.real (ball 0 1) :=
      ENNReal.toReal_pos (measure_ball_pos dx _ one_pos).ne' measure_ball_lt_top.ne
    rw [hz,mul_zero] at h
    exact ht.ne' h
  rw [scale,h,mul_div_cancel_right₀ _ hn]

end Split
end Maggi.Water
