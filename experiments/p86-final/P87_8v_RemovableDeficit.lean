import P87_8v_AnalyticMoments
open Filter Asymptotics
open scoped ENNReal Topology
namespace Lanzarini
noncomputable section

def p878v_normalizedVariance (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  p878v_normalizedMoment a b 2 t - t^2*(p878v_normalizedMoment a b 1 t)^2

def p878v_normalizedRate (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  2*p878v_normalizedMoment a b 1 t + t*deriv (p878v_normalizedMoment a b 1) t

def p878v_extendedDeficit (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  1-(p878v_normalizedRate a b t)^2/(4*(b 1)^2*p878v_normalizedVariance a b t)

theorem p878v_normalizedVariance_zero (a b : ℕ → ℝ) :
    p878v_normalizedVariance a b 0 = (b 1)^2 := by
  simp [p878v_normalizedVariance,p878v_normalizedMoment_zero a b 2 (by decide)]

theorem p878v_extendedDeficit_zero (a b : ℕ → ℝ) (hb1 : b 1 ≠ 0) :
    p878v_extendedDeficit a b 0 = 0 := by
  unfold p878v_extendedDeficit p878v_normalizedRate
  rw [p878v_normalizedVariance_zero,p878v_normalizedMoment_zero a b 1 (by decide)]
  simp only [zero_mul,add_zero]
  field_simp [hb1]
  <;> ring

theorem p878v_normalizedVariance_analytic (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    AnalyticAt ℝ (p878v_normalizedVariance a b) 0 := by
  have h1 := p878v_normalizedMoment_analytic a b C R hC hR hCR ha hb 1
  have h2 := p878v_normalizedMoment_analytic a b C R hC hR hCR ha hb 2
  exact h2.sub ((analyticAt_id.pow 2).mul (h1.pow 2))

theorem p878v_normalizedRate_analytic (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    AnalyticAt ℝ (p878v_normalizedRate a b) 0 := by
  have h1 := p878v_normalizedMoment_analytic a b C R hC hR hCR ha hb 1
  exact ((analyticAt_const (v:= (2:ℝ))).mul h1).add (analyticAt_id.mul h1.deriv)

theorem p878v_extendedDeficit_analytic (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0) :
    AnalyticAt ℝ (p878v_extendedDeficit a b) 0 := by
  have hV := p878v_normalizedVariance_analytic a b C R hC hR hCR ha hb
  have hK := p878v_normalizedRate_analytic a b C R hC hR hCR ha hb
  have hd : (4*(b 1)^2)*p878v_normalizedVariance a b 0 ≠ 0 := by
    rw [p878v_normalizedVariance_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb1)) (pow_ne_zero _ hb1)
  exact analyticAt_const.sub ((hK.pow 2).div (analyticAt_const.mul hV) hd)

theorem p878v_variance_factorization (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*|t| < 1) :
    p878_variance a b t = t^2*p878v_normalizedVariance a b t := by
  unfold p878_variance p878v_normalizedVariance
  rw [p878v_moment_factorization a b C hC ha hb 1 (by decide) t ht,
    p878v_moment_factorization a b C hC ha hb 2 (by decide) t ht]
  ring

theorem p878v_rate_factorization_eventually (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    ∀ᶠ t : ℝ in 𝓝 0,
      deriv (p877_moment a b 1) t = t*p878v_normalizedRate a b t := by
  have hF := p878v_normalizedMoment_analytic a b C R hC hR hCR ha hb 1
  have ho : IsOpen {t : ℝ | 3*C*|t| < 1} :=
    isOpen_lt (continuous_const.mul continuous_abs) continuous_const
  have h0 : (0:ℝ) ∈ {t : ℝ | 3*C*|t| < 1} := by simp
  filter_upwards [ho.mem_nhds h0,hF.eventually_analyticAt] with t ht htF
  have hd := ((hasDerivAt_id t).pow 2).mul htF.differentiableAt.hasDerivAt
  have hh : HasDerivAt (p877_moment a b 1)
      (2*t*p878v_normalizedMoment a b 1 t + t^2*deriv (p878v_normalizedMoment a b 1) t) t := by
    apply (show HasDerivAt (fun r : ℝ => r^2*p878v_normalizedMoment a b 1 r)
        (2*t*p878v_normalizedMoment a b 1 t + t^2*deriv (p878v_normalizedMoment a b 1) t) t from by
          simpa using hd).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds ht] with r hr
    exact p878v_moment_factorization a b C hC ha hb 1 (by decide) r hr
  rw [hh.deriv]
  unfold p878v_normalizedRate
  ring

theorem p878v_extendedDeficit_agrees (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0) :
    p878_deficit a b =ᶠ[𝓝[≠] 0] p878v_extendedDeficit a b := by
  have ho : IsOpen {t : ℝ | 3*C*|t| < 1} :=
    isOpen_lt (continuous_const.mul continuous_abs) continuous_const
  have h0 : (0:ℝ) ∈ {t : ℝ | 3*C*|t| < 1} := by simp
  have hRate := p878v_rate_factorization_eventually a b C R hC hR hCR ha hb
  have hnear : {t : ℝ | 3*C*|t| < 1} ∈ 𝓝[≠] 0 := nhdsWithin_le_nhds (ho.mem_nhds h0)
  filter_upwards [hnear,
      hRate.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hr hnt
  have ht0 : t ≠ 0 := hnt
  unfold p878_deficit p878v_extendedDeficit
  rw [hr,p878v_variance_factorization a b C hC ha hb t ht]
  by_cases hv : p878v_normalizedVariance a b t = 0
  · simp [hv]
  · field_simp [hb1,ht0,hv]
    <;> ring

theorem p878v_deficit_removable (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0) :
    ∃ D : ℝ → ℝ, AnalyticAt ℝ D 0 ∧ D 0 = 0 ∧
      p878_deficit a b =ᶠ[𝓝[≠] 0] D :=
  ⟨p878v_extendedDeficit a b,
    p878v_extendedDeficit_analytic a b C R hC hR hCR ha hb hb1,
    p878v_extendedDeficit_zero a b hb1,
    p878v_extendedDeficit_agrees a b C R hC hR hCR ha hb hb1⟩

#print axioms p878v_normalizedVariance_zero
#print axioms p878v_extendedDeficit_zero
#print axioms p878v_normalizedVariance_analytic
#print axioms p878v_normalizedRate_analytic
#print axioms p878v_extendedDeficit_analytic
#print axioms p878v_variance_factorization
#print axioms p878v_rate_factorization_eventually
#print axioms p878v_extendedDeficit_agrees
#print axioms p878v_deficit_removable
end
end Lanzarini
