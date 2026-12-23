import Maggi.ScalarMass
open Set MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal CompactlySupported
noncomputable section
namespace Maggi.Water


variable {K : Type*} [MeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem norm_l1_l2 (f : Lp E 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖Lp.const 2 μ (1:ℝ)‖ * ‖f‖ := by
  let h := (Lp.memLp f).norm
  let u := h.toLp _
  have hu := h.coeFn_toLp
  have he : (∫ x, ‖f x‖ ∂μ) = ⟪Lp.const 2 μ (1:ℝ),u⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu,Lp.coeFn_const 2 μ (1:ℝ)] with x hx h1
    rw [h1]; simp [u,hx]
  rw [he]
  refine ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_left
    (Lp.norm_le_norm_of_ae_le ?_) (norm_nonneg _))
  filter_upwards [hu] with x hx
  simp [u,hx]

theorem hilbert_flux [CompleteSpace E] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (i : V →ₗ[ℝ] Lp E 2 μ) (T : V →ₗ[ℝ] ℝ)
    (hb : ∀ v, T v ≤ ∫ x, ‖i v x‖ ∂μ) :
    ∃ w : K → E , Integrable w μ ∧ (∫ x, ‖w x‖ ∂μ) ≤ μ.real univ ∧
      ∀ v, T v = ∫ x, ⟪i v x,w x⟫ ∂μ := by
  let u := Lp.const 2 μ (1:ℝ)
  obtain ⟨g,hg,h⟩ := dominated_lift i T (fun x => ‖u‖*‖x‖)
    (fun c hc x => by simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_left_comm])
    (fun x y => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le x y) (norm_nonneg _))
    (fun v => (hb v).trans (norm_l1_l2 _))
  have bd (x : Lp E 2 μ) : ‖g x‖ ≤ ‖u‖ * ‖x‖ := by
    rw [Real.norm_eq_abs,abs_le]
    have q := h (-x)
    rw [map_neg,norm_neg] at q
    exact ⟨neg_le.mp q,h x⟩
  let G := g.mkContinuous ‖u‖ bd
  obtain ⟨w,hw⟩ := (InnerProductSpace.toDual ℝ (Lp E 2 μ)).surjective G
  have nw : ‖w‖ ≤ ‖u‖ := by
    rw [← (InnerProductSpace.toDual ℝ (Lp E 2 μ)).norm_map w,hw]
    exact G.opNorm_le_bound (norm_nonneg _) bd
  refine ⟨w,(Lp.memLp w).integrable (by norm_num),?_,?_⟩
  · refine (norm_l1_l2 w).trans ((mul_le_mul_of_nonneg_left nw (norm_nonneg u)).trans ?_)
    change ‖u‖ * ‖u‖ ≤ _
    rw [← real_inner_self_eq_norm_mul_norm,L2.inner_def]
    have eq : (∫ x, ⟪u x,u x⟫ ∂μ) = ∫ _ : K, (1:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const 2 μ (1:ℝ)] with x hx
      unfold u; rw [hx]; simp
    rw [eq,integral_const,smul_eq_mul,mul_one]
  intro v
  rw [← L2.inner_def,real_inner_comm,← hg]
  change G (i v) = _
  rw [← hw]
  rfl

end Maggi.Water
