import Maggi.Density
import Maggi.Upper
import Maggi.Iteration

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

noncomputable section
namespace Maggi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {μ dx : Measure E} {ν : E → E}
  {m : ℕ} {Λ r₀ γ : ℝ} {A F : Set E}

def NearDecay (μ : Measure E) (ν : E → E) (m : ℕ) (γ : ℝ) (S : Set E) : Prop :=
  ∀ x ∈ S ∩ reduced (avg μ ν), ∃ U ∈ 𝓝 x, Nonempty (Decay μ ν m γ (U ∩ S))

/-- The unweighted tilting estimate with constants independent of γ. Since
the cylinder radius is 3s and the normalization is s^m, the coefficient
of the linear error here is 3^(m+1) times Λ. -/
def Improvement (μ : Measure E) (ν : E → E) (m : ℕ) (Λ : ℝ) (S : Set E) : Prop :=
  ∀ z ∈ S ∩ reduced (avg μ ν), ∃ U ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
      ∀ x ∈ U ∩ S, ∀ s : ℝ, 0 < s → s ≤ r → ∀ w : E, ‖w‖ = 1 →
        excess μ ν m x s w ≤ ε →
        3^(m+1)*Λ*s ≤ excess μ ν m x s w →
        ∃ v : E, ‖v‖ = 1 ∧ excess μ ν m x (s*a) v ≤
          C*(a^2 * excess μ ν m x s w + a*(3^(m+1)*Λ*s))

theorem choose_scale (C : ℝ) (hg : γ < 1/2) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 ∧ 2*C*a ≤ (a^γ)^2 := by
  have he : 0 < 1 - γ*2 := by linarith
  have ht : Tendsto (fun a : ℝ => 2*C*a^(1-γ*2)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow he.ne'] using
      ((Real.continuousAt_rpow_const 0 _ (Or.inr he.le)).tendsto.const_mul (2*C))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (ht.eventually_lt_const zero_lt_one)] with a ha ha1 hb
  have hp := mem_Ioi.mp ha
  refine ⟨hp,ha1,?_⟩
  calc
    2*C*a = (2*C*a^(1-γ*2)) * a^(γ*2) := by
      rw [mul_assoc (2*C), ← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
    _ ≤ a^(γ*2) := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (le_of_lt hb)
    _ = _ := by simpa using Real.rpow_mul_natCast hp.le γ 2

theorem Improvement.decay {S : Set E} (imp : Improvement μ ν m Λ S)
    (hΛ : 0 ≤ Λ) (hg : γ < 1/2) : NearDecay μ ν m γ S := by
  intro z hz
  obtain ⟨U,hU,C,hC,hi⟩ := imp z hz
  obtain ⟨a,⟨ha,ha1,hchoice⟩,ε,r,hε,hr,himp⟩ := ((choose_scale C hg).and hi).exists
  let K := 3^(m+1)*Λ / (a^m*(a^γ)^2)
  have eq (s : ℝ) : K*s*(a^m*(a^γ)^2) = 3^(m+1)*Λ*s := by
    have hp := Real.rpow_pos_of_pos ha γ
    unfold K
    field_simp
  refine ⟨U,hU,⟨⟨a,K,C,ε,r,ha,ha1,by unfold K; positivity,hC,hε,hr,hchoice,?_⟩⟩⟩
  intro x hx s hs hs' w hw he
  rw [eq]
  exact himp x hx s hs hs' w hw he

open Classical in
def normal (μ : Measure E) (ν : E → E) (x : E) : E :=
  if h : x ∈ reduced (avg μ ν) then Classical.choose h else 0

theorem normal_spec {x : E} (hx : x ∈ reduced (avg μ ν)) :
    dist (normal μ ν x) 0 = 1 ∧ Tendsto (avg μ ν x) (𝓝[>] (0:ℝ)) (𝓝 (normal μ ν x)) := by
  rw [normal, dif_pos hx]
  exact Classical.choose_spec hx

variable [FiniteDimensional ℝ E] [BorelSpace E] [dx.IsAddHaarMeasure]
  [IsLocallyFiniteMeasure μ]

namespace Minimizer
variable (h : Minimizer dx A F μ ν Λ r₀) (c : Cuts dx A F μ m)
include h c

theorem singular_null (hm : 0 < m) [μ.OuterRegular] :
    μH[(m:ℝ)] ((A ∩ frontier F) \ reduced (avg μ ν)) = 0 := by
  apply h.toPolar.singular c.L_nonneg
  intro x hx
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp (h.openA.mem_nhds hx.1)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.hr)] with r hr hrb hr₀
  exact c.lower h hm hx (mem_Ioi.mp hr) (mem_Iio.mp hr₀)
    ((closedBall_subset_ball (mem_Iio.mp hrb)).trans hb')

set_option maxHeartbeats 600000 in
theorem build_patch (dim : Module.finrank ℝ E = m+1) (hm : 0 < m)
    (hg : 0 < γ) (hg1 : γ < 1/2) (decay : NearDecay μ ν m γ (A ∩ frontier F))
    {x : E} (hx : x ∈ A ∩ reduced (avg μ ν)) :
    ∃ R : ℝ, 0 < R ∧ Nonempty (Patch (avg μ ν) (ball x R ∩ (A ∩ frontier F)) γ R) := by
  obtain ⟨U,hU,⟨d⟩⟩ := decay x ⟨⟨hx.1,h.boundary hx.1 hx.2⟩,hx.2⟩
  obtain ⟨u,hu,lim⟩ := hx.2
  rw [dist_zero_right] at hu
  have hA := h.openA.mem_nhds hx.1
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp (inter_mem hA hU)
  obtain ⟨M,hM⟩ := h.toRepresents.upper dim hA hu lim
  have he := h.toPolar.initial hu lim hM d.hε
  have hK : Tendsto (fun r : ℝ => d.K*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id.const_mul d.K) : Tendsto _ _ (𝓝 (d.K*(0:ℝ))))
  have hr : ∀ᶠ R : ℝ in 𝓝[>] 0,
      0 < R ∧ R < b/2 ∧ R < r₀ ∧ R < d.r₀ ∧ d.K*R < d.ε := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hb)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.hr),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds d.hr), hK.eventually_lt_const d.hε]
      with R h1 h2 h3 h4 h5 using ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨R,⟨hR,hbR,hr₀,hd,hε⟩,hinit⟩ := (hr.and he).exists
  refine ⟨R,hR,⟨d.patch h.toPolar hg hg1 c.L_nonneg hR hd.le hε.le hu ?_
    (fun y hy => hinit y hy.1) ?_⟩⟩
  · intro y hy
    exact ⟨(hb' (ball_subset_ball (by linarith : R ≤ b) hy.1)).2,hy.2⟩
  intro z hz t ht htR
  apply c.lower h hm hz.2 ht (htR.trans_lt hr₀)
  intro y hy
  have hh : dist y x < b := by linarith [dist_triangle y z x, mem_closedBall.mp hy, mem_ball.mp hz.1]
  exact (hb' (mem_ball.mpr hh)).1

theorem normals (dim : Module.finrank ℝ E = m+1) (hm : 0 < m)
    (hg : 0 < γ) (hg1 : γ < 1/2) (decay : NearDecay μ ν m γ (A ∩ frontier F))
    {x : E} (hx : x ∈ A ∩ reduced (avg μ ν)) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ball x R ∩ (A ∩ frontier F) ⊆ reduced (avg μ ν) ∧
      ∀ y ∈ ball x R ∩ (A ∩ frontier F), ∀ z ∈ ball x R ∩ (A ∩ frontier F),
        dist (normal μ ν y) (normal μ ν z) ≤ C * dist y z ^ γ := by
  obtain ⟨R,hR,⟨p⟩⟩ := h.build_patch c dim hm hg hg1 decay hx
  obtain ⟨N,hN,hholder⟩ := p.regular
  have eqN (z : ↥(ball x R ∩ (A ∩ frontier F))) : normal μ ν z = N z :=
    tendsto_nhds_unique (normal_spec (p.subset_reduced z.property)).2 (hN z).2
  have inc : ball x (R/2) ∩ (A ∩ frontier F) ⊆ ball x R ∩ (A ∩ frontier F) :=
    fun _ hy => ⟨ball_subset_ball (half_le_self hR.le) hy.1,hy.2⟩
  refine ⟨R/2,2*p.bound,half_pos hR,mul_nonneg (by norm_num) p.bound_nonneg,
    inc.trans p.subset_reduced,?_⟩
  intro y hy z hz
  have hd : dist y z ≤ R := by
    linarith [dist_triangle_right y z x, mem_ball.mp hy.1, mem_ball.mp hz.1]
  have hh := hholder ⟨y,inc hy⟩ ⟨z,inc hz⟩ hd
  rwa [← eqN, ← eqN] at hh

theorem relatively_open (dim : Module.finrank ℝ E = m+1) (hm : 0 < m)
    (hg : 0 < γ) (hg1 : γ < 1/2) (decay : NearDecay μ ν m γ (A ∩ frontier F)) :
    IsOpen {x : ↥(A ∩ frontier F) | x.val ∈ reduced (avg μ ν)} := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨R,hR,⟨p⟩⟩ := h.build_patch c dim hm hg hg1 decay ⟨x.property.1,hx⟩
  exact ⟨R,hR,fun y hy => p.subset_reduced ⟨hy,y.property⟩⟩

end Minimizer
end Maggi
