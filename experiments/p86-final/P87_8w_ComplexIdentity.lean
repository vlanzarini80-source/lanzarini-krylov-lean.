import P87_8w_ComplexMoments
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878w_productMoment_differentiableOn (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) :
    DifferentiableOn ℂ (p878w_productMoment a b j) (Metric.ball (0:ℂ) R) := by
  obtain ⟨w,hw,hbound⟩ := p878w_productMoment_majorant a b C R S hC hR hRS hCS ha hb j
  unfold p878w_productMoment
  refine Complex.differentiableOn_tsum_of_summable_norm hw ?_ Metric.isOpen_ball ?_
  · intro n z hz
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball,dist_zero_right] using hz
    have htime : 3*C*‖z‖ < 1 := (mul_lt_mul_of_pos_left (hzR.trans hRS) (by positivity)).trans hCS
    have htime' : 3*C*‖-z‖ < 1 := by simpa only [norm_neg] using htime
    have hplus := (p875_eval n).differentiableAt.comp z
      (p874_series_deriv a b C hC ha hb z htime 0).differentiableAt
    have hminus := (p875_eval n).differentiableAt.comp (-z)
      (p874_series_deriv a b C hC ha hb (-z) htime' 0).differentiableAt
    have hp : DifferentiableAt ℂ (fun z => p873_series a b z 0 n) z := hplus
    have hm : DifferentiableAt ℂ (fun z => p873_series a b (-z) 0 n) z := hminus.comp z differentiableAt_id.neg
    exact (((hasDerivAt_const z ((n:ℂ)^j)).differentiableAt.mul hm).mul hp).differentiableWithinAt
  · intro n z hz
    exact hbound z (le_of_lt (by simpa [Metric.mem_ball,dist_zero_right] using hz)) n

theorem p878w_productMoment_analyticAt (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) :
    AnalyticAt ℂ (p878w_productMoment a b j) 0 :=
  (p878w_productMoment_differentiableOn a b C R S hC hR hRS hCS ha hb j).analyticAt
    (Metric.ball_mem_nhds 0 hR)

theorem p878w_ofReal_punctured :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)))
  · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ ({0}:Set ℝ)ᶜ)] with t ht
    simpa using ht

theorem p878w_analytic_identity_real (F G : ℂ → ℂ) (hF : AnalyticAt ℂ F 0)
    (hG : AnalyticAt ℂ G 0) (he : ∀ᶠ t : ℝ in 𝓝[≠] 0, F (t:ℂ) = G (t:ℂ)) :
    F =ᶠ[𝓝 0] G :=
  (hF.frequently_eq_iff_eventually_eq hG).mp (p878w_ofReal_punctured.frequently he.frequently)

theorem p878w_productMoment_factor (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) (hj : 0 < j) :
    p878w_productMoment a b j =ᶠ[𝓝 0] (fun z : ℂ => z^2*p878v_holoMoment a b j z) := by
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  apply p878w_analytic_identity_real
    _ _ (p878w_productMoment_analyticAt a b C R S hC hR hRS hCS ha hb j)
    ((analyticAt_id.pow 2).mul (p878v_holoMoment_analytic a b C R hC hR hCR ha hb j))
  have ho : IsOpen {t : ℝ | |t| < R} := isOpen_lt continuous_abs continuous_const
  have h0 : (0:ℝ) ∈ {t : ℝ | |t| < R} := by simpa using hR
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, |t| < R := ho.mem_nhds h0
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with t ht
  change p878w_productMoment a b j (t:ℂ) = (t:ℂ)^2*p878v_holoMoment a b j (t:ℂ)
  have htime : 3*C*|t| < 1 := (mul_lt_mul_of_pos_left (ht.trans hRS) (by positivity)).trans hCS
  have htime' : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using htime
  rw [p878w_productMoment_real a b C hC ha hb t htime' j,
    p878v_moment_factorization a b C hC ha hb j hj t htime,
    p878v_holoMoment_real a b C R hC hR hCR ha hb j t ht.le]
  push_cast
  rfl

#print axioms p878w_productMoment_differentiableOn
#print axioms p878w_productMoment_analyticAt
#print axioms p878w_ofReal_punctured
#print axioms p878w_analytic_identity_real
#print axioms p878w_productMoment_factor
end
end Lanzarini
