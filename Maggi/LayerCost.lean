import Maggi.SelectLevel
open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal NNReal symmDiff

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {dx μ σ : Measure E}
  [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure σ] [dx.IsAddHaarMeasure]
  {K A F G H : Set E} {ν η X : E → E} {C : ℝ}

variable {u φ : E → ℝ} {S : Set E} {d L e t b : ℝ}
open Real


def blend (d : ℝ) (u : E → ℝ) (t : ℝ) (y : E) := stepVal d (u y) t
def blendRate (d : ℝ) (u : E → ℝ) (t : ℝ) (y : E) := stepRate d (u y) t

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem blend_cont (d : ℝ) (hu : Continuous u) : Continuous (Function.uncurry (blend d u)) := by
  unfold Function.uncurry blend stepVal
  exact smoothTransition.continuous.comp (by fun_prop)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem rate_continuous (d : ℝ) (hu : Continuous u) : Continuous (Function.uncurry (blendRate d u)) := by
  unfold Function.uncurry blendRate stepRate
  exact (((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
    ((hu.comp continuous_snd).sub continuous_fst |>.div_const d)).div_const d

theorem layer_int {f : ℝ → E → ℝ} (hf : Continuous (Function.uncurry f))
    (hk : IsCompact K) (hs : S ⊆ K) :
    Integrable (Function.uncurry f) (levels.prod (μ.restrict S)) := by
  rw [levels,Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod hk)).mono_set
    (prod_mono Ioc_subset_Icc_self hs)

def budget (μ σ : Measure E) (K : Set E) (L : ℝ) (a : E → ℝ) (c : ℝ) :=
  μ.real K - (∫ y in K, a y ∂μ) + (∫ y in K, a y ∂σ) + L*c

def expense (dx μ σ : Measure E) (K S : Set E) (L d : ℝ) (u : E → ℝ) (t : ℝ) :=
  budget μ σ K L (blend d u t) (∫ y in S, blendRate d u t y ∂dx)

theorem expense_average (dx μ σ : Measure E) [dx.IsAddHaarMeasure]
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure σ] (hk : IsCompact K) (hs : S ⊆ K)
    (hl : 0 < L) (hd : 0 < d) (hc : Continuous φ) (hb : ∀ y, φ y ∈ Icc (0:ℝ) 1)
    (hu : Continuous u) (ha : ∀ y, φ y - e + d ≤ u y ∧ u y ≤ φ y) :
    Integrable (expense dx μ σ K S L d u) levels ∧
    (∫ t, expense dx μ σ K S L d u t ∂levels) ≤
      budget μ σ K L φ (dx.real S) + μ.real K * e := by
  have hi := layer_int (μ := μ) (blend_cont d hu) hk (Subset.refl K)
  have hj := layer_int (μ := σ) (blend_cont d hu) hk (Subset.refl K)
  have hh := layer_int (μ := dx) (rate_continuous d hu) hk hs
  have ih := (integrable_const (μ.real K)).sub hi.integral_prod_left
  have iq := ih.add hj.integral_prod_left
  have il := hh.integral_prod_left.const_mul L
  refine ⟨iq.add il,?_⟩
  have q (y : E) := value_integral hd (hb y) (ha y).2 (ha y).1
  have he : IntegrableOn (fun _ => e) K μ := integrableOn_const.mpr (.inr hk.measure_lt_top)
  have low := integral_mono ((hc.continuousOn.integrableOn_compact hk).sub he)
    hi.integral_prod_right (fun y => (q y).1)
  simp only [Pi.sub_apply] at low
  rw [integral_sub (hc.continuousOn.integrableOn_compact hk) he,setIntegral_const,smul_eq_mul] at low
  have high := integral_mono hj.integral_prod_right (hc.continuousOn.integrableOn_compact hk)
    (fun y => (q y).2)
  have fin : dx S < ⊤ := (measure_mono hs).trans_lt hk.measure_lt_top
  have last := integral_mono hh.integral_prod_right
    (show IntegrableOn (fun _ => (1:ℝ)) S dx from integrableOn_const.mpr (.inr fin))
    (fun y => (rate_integral hd (u y)))
  rw [setIntegral_const,smul_eq_mul,mul_one] at last
  unfold expense budget
  simp only [Function.uncurry,Pi.add_apply,Pi.sub_apply] at ih iq il
  have ia := hi.integral_prod_left
  have ib := hj.integral_prod_left
  simp only [Function.uncurry] at ia ib
  rw [integral_add (g := fun t => L * ∫ y in S, blendRate d u t y ∂dx) (f := fun t => μ.real K - (∫ y in K, blend d u t y ∂μ) + ∫ y in K, blend d u t y ∂σ) (by exact iq) il,integral_add (f := fun t => μ.real K - (∫ y in K, blend d u t y ∂μ)) ih ib,
    integral_sub (integrable_const _) ia,integral_const,
    integral_const_mul,integral_integral_swap hi,integral_integral_swap hj,integral_integral_swap hh]
  simp only [measureReal_univ_eq_one,one_smul]
  unfold Function.uncurry at low high last
  linarith only [low,high,mul_le_mul_of_nonneg_left last hl.le]
end Maggi.Water
