import P87_8w_ComplexIdentity
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878w_powerSeries_analyticOn_ball (c : ℕ → ℂ) (R : ℝ) (hR : 0 < R)
    (hs : Summable (fun k : ℕ => ‖c k‖*R^k)) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' k : ℕ, c k*z^k) (Metric.ball 0 R) := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let r : NNReal := ⟨R,hR.le⟩
  have hr : (r:ℝ≥0∞) ≤ p.radius :=
    p.le_radius_of_summable (r:=r) (by simpa only [p,r,FormalMultilinearSeries.ofScalars_norm] using hs)
  have hr0 : 0 < (r:ℝ≥0∞) := ENNReal.coe_pos.mpr (by exact_mod_cast hR)
  have hp := p.hasFPowerSeriesOnBall (hr0.trans_le hr)
  have he : p.sum = (fun z : ℂ => ∑' k : ℕ, c k*z^k) := by
    funext z
    unfold FormalMultilinearSeries.sum
    simp only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
  rw [← he]
  intro z hz
  apply hp.analyticOnNhd
  have hz' : ‖z‖ < R := by simpa [Metric.mem_ball,dist_zero_right] using hz
  rw [EMetric.mem_ball,edist_dist,dist_zero_right]
  exact ((ENNReal.ofReal_lt_coe_iff (b:=r) (norm_nonneg z)).mpr hz').trans_le hr

theorem p878w_holoMoment_analyticOn_ball (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) :
    AnalyticOnNhd ℂ (p878v_holoMoment a b j) (Metric.ball 0 R) := by
  apply p878w_powerSeries_analyticOn_ball _ R hR
  simpa only [Complex.norm_real] using p878v_realCoeff_summable a b C R hC hR hCR ha hb j

theorem p878w_productMoment_factor_disc (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) (hj : 0 < j) (z : ℂ)
    (hz : 3*C*‖z‖ < 1) :
    p878w_productMoment a b j z = z^2*p878v_holoMoment a b j z := by
  have hc : 0 < 3*C := by positivity
  have hz' : ‖z‖ < 1/(3*C) := (lt_div_iff₀ hc).2 (by linarith)
  obtain ⟨R,hzR,hR⟩ := exists_between hz'
  obtain ⟨S,hRS,hS⟩ := exists_between hR
  have hR0 : 0 < R := (norm_nonneg z).trans_lt hzR
  have hCS : 3*C*S < 1 := by linarith [(lt_div_iff₀ hc).1 hS]
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0]
    exact (mul_lt_mul_of_pos_left hRS hc).trans hCS
  have hf := (p878w_productMoment_differentiableOn a b C R S hC hR0 hRS hCS ha hb j).analyticOnNhd Metric.isOpen_ball
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => z^2*p878v_holoMoment a b j z) (Metric.ball 0 R) :=
    (analyticOnNhd_id.pow 2).mul (p878w_holoMoment_analyticOn_ball a b C R hC hR0 hCR ha hb j)
  have he := hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_ball (0:ℂ) R).isPreconnected (Metric.mem_ball_self hR0)
    (p878w_productMoment_factor a b C R S hC hR0 hRS hCS ha hb j hj)
  exact he (by simpa [Metric.mem_ball,dist_zero_right] using hzR)

#print axioms p878w_powerSeries_analyticOn_ball
#print axioms p878w_holoMoment_analyticOn_ball
#print axioms p878w_productMoment_factor_disc
end
end Lanzarini
