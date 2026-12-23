import Maggi.Graph

open Metric Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section
namespace Maggi.Water
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ dx : Measure E} [IsLocallyFiniteMeasure μ] {ν : E → E}
  {F A : Set E} {x v : E} {Λ r₀ R γ : ℝ}

/-- At a reduced point, the set blows up to the oriented half-space,
uniformly away from its bounding plane. -/
def TangentLaw (μ : Measure E) (ν : E → E) (A F : Set E) : Prop :=
  ∀ y ∈ A, ∀ w : E, ‖w‖ = 1 → Tendsto (avg μ ν y) (𝓝[>] (0:ℝ)) (𝓝 w) →
    ∀ d : ℝ, 0 < d → ∀ᶠ r : ℝ in 𝓝[>] 0, Slab F y r d w

/-- Transfer a continuous representative of the polar to every point of
the support. This avoids using an area formula for graphs. -/
theorem Field.reduced (g : Field F x v R γ) (hg : 0 < γ)
    (h : Minimizer dx A F μ ν Λ r₀) (ha : ball x R ⊆ A)
    (agree : ∀ᵐ y ∂μ, y ∈ ball x (R/2) → y ∈ frontier F ∧ ν y = g.N y)
    (hR : 0 < R) {y : E} (hy : y ∈ ball x (R/2) ∩ frontier F) :
    y ∈ Maggi.reduced (avg μ ν) := by
  have hdy := mem_ball.mp hy.1
  have hs := (h.normalized y (ha (mem_ball.mpr (by linarith)))).mp hy.2
  refine ⟨g.N y,by rw [dist_zero_right,g.unit y hy],?_⟩
  have ht : Tendsto (fun r : ℝ => g.C*r^γ) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hg.ne'] using
      ((Real.continuousAt_rpow_const 0 γ (Or.inr hg.le)).tendsto.const_mul g.C)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hdy)),mem_nhdsWithin_of_mem_nhds
      (ht.eventually_lt_const hε)] with r hr hd he
  let B := closedBall y r
  have hd' := mem_Iio.mp hd
  have hr' := mem_Ioi.mp hr
  have hf : μ B < ⊤ := measure_closedBall_lt_top
  have hp : 0 < μ.real B := ENNReal.toReal_pos
    (fun hz => hs r hr' (measure_mono_null ball_subset_closedBall hz)) hf.ne
  have est : ∀ᵐ z ∂(μ.restrict B), ‖ν z - g.N y‖ ≤ g.C*r^γ := by
    filter_upwards [ae_restrict_of_ae agree,ae_restrict_mem (μ := μ)
      (show MeasurableSet B from measurableSet_closedBall)] with z hz hzB
    have hzy := mem_closedBall.mp hzB
    have hzx : z ∈ ball x (R/2) := mem_ball.mpr (by linarith [dist_triangle z y x])
    obtain ⟨hzF,eq⟩ := hz hzx
    rw [eq,← dist_eq_norm]
    exact (g.pair z ⟨hzx,hzF⟩ y hy (by linarith [dist_nonneg (x:=y) (y:=x)])).1.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hzy hg.le) g.hC)
  have hi : IntegrableOn (fun _ => g.N y) B μ := integrableOn_const.mpr (.inr hf)
  have hint := norm_setIntegral_le_of_norm_le_const_ae hf est
  rw [integral_sub (h.toPolar.integrable hf.ne) hi,setIntegral_const,
    ← measure_smul_setAverage ν hf.ne,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos hp,mul_comm (g.C*r^γ)] at hint
  rw [dist_eq_norm]
  exact (le_of_mul_le_mul_left hint hp).trans_lt he

/- Construct a complete patch around each reduced point, including a
representative of the polar on the entire boundary patch. -/
set_option maxHeartbeats 800000 in
theorem patch (h : Minimizer dx A F μ ν Λ r₀) (law : TangentLaw μ ν A F)
    (hx : x ∈ A ∩ reduced (avg μ ν)) (hg : 0 < γ) (hg1 : γ < 1/2)
    {U : Set E} (hU : U ∈ 𝓝 x) (s : Step F (U ∩ (A ∩ frontier F)) Λ γ) :
    ∃ R : ℝ, 0 < R ∧ ball x R ⊆ A ∧
      Nonempty (Field F x (normal μ ν x) R γ) ∧
      ball x (R/2) ∩ frontier F ⊆ reduced (avg μ ν) := by
  let q := s.a ^ γ
  have ha := s.ha
  have hq : 0 < q := Real.rpow_pos_of_pos ha γ
  have hq1 : q < 1 := Real.rpow_lt_one ha.le s.ha1 hg
  have h1 := sub_pos.mpr hq1
  let D := turn s.a / (1-q)
  have hD : 0 < D := by unfold D turn; positivity
  let Z := 2*D+8+2/s.a
  have hZ : 0 < Z := by unfold Z; positivity
  let e := min s.ε (min (1/8) ((1/4) / Z))
  have he : 0 < e := lt_min s.he (lt_min (by norm_num) (by positivity))
  have he₀ : e ≤ s.ε := min_le_left _ _
  have he₁ : e ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have he₂ : e ≤ (1/4)/Z := (min_le_right _ _).trans (min_le_right _ _)
  let L := turn s.a*e/(1-q)
  have hL : 0 ≤ L := by unfold L turn; positivity
  have small : K s.a e L ≤ 1/4 := by
    have eq : K s.a e L = e*Z := by unfold K Z L D; ring
    rw [eq]
    exact (le_div_iff₀ hZ).mp he₂
  let v := normal μ ν x
  have hv : ‖v‖ = 1 := by simpa [v] using (normal_spec hx.2).1
  have hv' := law x hx.1 v hv (normal_spec hx.2).2 (e/4) (by positivity)
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (h.openA.mem_nhds hx.1))
  have hδ := mul_pos s.hd he
  have ht : Tendsto (fun r : ℝ => Λ*r) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.const_mul Λ : Tendsto _ _ (𝓝 (Λ*(0:ℝ))))
  have ht₂ : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id.const_mul (2:ℝ)) : Tendsto _ _ (𝓝 (2*(0:ℝ)))),?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos (by norm_num) (mem_Ioi.mp hr)
  have good : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < b ∧ r < s.r₀ ∧ Λ*r < s.δ*e := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.hr),mem_nhdsWithin_of_mem_nhds
        (ht.eventually_lt_const hδ)] with r h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨R,⟨hR,hbR,hr,hf⟩,init⟩ := (good.and (ht₂.eventually hv')).exists
  have inc : ball x R ⊆ U ∩ A := (ball_subset_ball hbR.le).trans hb'
  have hA := inc.trans inter_subset_right
  let T := ball x (R/2) ∩ frontier F
  have track (y : E) (hy : y ∈ T) :
      ∃ w, dist v w ≤ L ∧ Track F y w R e s.a q L := by
    have hd : dist y x ≤ R := (mem_ball.mp hy.1).le.trans (half_le_self hR.le)
    have hy' := inc (mem_ball.mpr ((mem_ball.mp hy.1).trans (half_lt_self hR)))
    exact s.track hg hg1 ⟨hy'.1,hy'.2,hy.2⟩ hR hr.le he he₀ hf.le (init.move hy.2 hd)
  choose! N hN using track
  have init' : Slab F x (R/2) (1/8) v :=
    init.restrict (by linarith) (by nlinarith)
  obtain ⟨g,eq⟩ := field_of_tracks N hR hg ha s.ha1 he.le hL small init' hN
  have agree : ∀ᵐ y ∂μ, y ∈ ball x (R/2) → y ∈ frontier F ∧ ν y = g.N y := by
    filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average h.toPolar.localL1,
      h.toPolar.unit] with y hy hu
    intro hd
    have hya := hA (ball_subset_ball (half_le_self hR.le) hd)
    have hl : Tendsto (avg μ ν y) (𝓝[>] (0:ℝ)) (𝓝 (ν y)) :=
      hy.comp (Besicovitch.tendsto_filterAt μ y)
    have hyf := h.boundary hya ⟨ν y,by rwa [dist_zero_right],hl⟩
    rw [eq]
    exact ⟨hyf,((hN y ⟨hd,hyf⟩).2.tangent hR ha s.ha1 hq hq1 he.le
      (law y hya (ν y) hu hl)).symm⟩
  exact ⟨R,hR,hA,⟨g⟩,fun _ hy => g.reduced hg h hA agree hR hy⟩

end Maggi.Water
