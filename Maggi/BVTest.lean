import Maggi.LocalPolar
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def fields (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (E → E) where
  carrier := {X | ContDiff ℝ 1 X ∧ HasCompactSupport X}
  add_mem' := fun h k => ⟨h.1.add k.1,h.2.add k.2⟩
  zero_mem' := ⟨contDiff_const,by simp [HasCompactSupport,tsupport]⟩
  smul_mem' := by
    intro c X h
    change ContDiff ℝ 1 (fun y => c • X y) ∧ HasCompactSupport (fun y => c • X y)
    exact ⟨contDiff_const.smul h.1,h.2.smul_left⟩

omit [FiniteDimensional ℝ E] in
theorem field_spec (X : fields E) : ContDiff ℝ 1 X.val ∧ HasCompactSupport X.val := X.property

variable [MeasurableSpace E] [BorelSpace E] {dx μ σ : Measure E}
  [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure σ] [dx.IsAddHaarMeasure]
  {K A F G H : Set E} {ν η X : E → E} {C : ℝ}

theorem div_int (dx : Measure E) [IsLocallyFiniteMeasure dx] (hc : ContDiff ℝ 1 X)
    (hs : HasCompactSupport X) : Integrable (divergence X) dx :=
  (div_cont hc).integrable_of_hasCompactSupport
    (hs.isCompact.of_isClosed_subset (isClosed_tsupport _) div_supp)

theorem normal_int (p : Polar μ ν) (hc : Continuous X) (hs : HasCompactSupport X) :
    Integrable (fun y => ⟪X y,ν y⟫) μ := by
  refine Integrable.mono' (hc.integrable_of_hasCompactSupport (μ := μ) hs).norm
    (hc.aestronglyMeasurable.inner p.measurable) ?_
  filter_upwards [p.unit] with y hy
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by simp [hy])

def restrict_field (K : Set E) : fields E →ₗ[ℝ] C(↥K,E) where
  toFun X := ⟨fun y => X.val y,(field_spec X).1.continuous.comp continuous_subtype_val⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def div_fun (dx : Measure E) [IsLocallyFiniteMeasure dx] (G : Set E) : fields E →ₗ[ℝ] ℝ where
  toFun X := ∫ y in G, divergence X.val y ∂dx
  map_add' := by
    intro X Y
    have h (y : E) : divergence (X+Y).val y = divergence X.val y + divergence Y.val y := by
      unfold divergence
      change traceOp (fderiv ℝ (fun z => X.val z + Y.val z) y) = _
      rw [((((field_spec X).1.differentiable le_rfl y).hasFDerivAt).add
        ((field_spec Y).1.differentiable le_rfl y).hasFDerivAt).fderiv,map_add]
    simp only [h]
    exact integral_add (div_int _ (field_spec X).1 (field_spec X).2) (div_int _ (field_spec Y).1 (field_spec Y).2)
  map_smul' := by
    intro c X
    have h (y : E) : divergence (c • X).val y = c * divergence X.val y := by
      unfold divergence
      change traceOp (fderiv ℝ (fun z => c • X.val z) y) = _
      rw [(((field_spec X).1.differentiable le_rfl y).hasFDerivAt.const_smul c).fderiv,map_smul]
      rfl
    simp only [h,integral_const_mul,RingHom.id_apply,smul_eq_mul]

def flux_fun (p : Polar μ ν) (K : Set E) : fields E →ₗ[ℝ] ℝ where
  toFun X := ∫ y in K, ⟪X.val y,ν y⟫ ∂μ
  map_add' := by
    intro X Y
    simp only [Submodule.coe_add,Pi.add_apply,inner_add_left]
    exact integral_add (normal_int p (field_spec X).1.continuous (field_spec X).2).integrableOn
      (normal_int p (field_spec Y).1.continuous (field_spec Y).2).integrableOn
  map_smul' := by
    intro c X
    simp [real_inner_smul_left,integral_const_mul]
end Maggi.Water
