import P87_8v_RemovableDeficit
open Filter
open scoped ENNReal Topology
namespace Lanzarini
noncomputable section

def p878v_holoMoment (a b : ℕ → ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (p878v_realCoeff a b j (k+2):ℂ)*z^k

theorem p878v_holoMoment_analytic (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) :
    AnalyticAt ℂ (p878v_holoMoment a b j) 0 := by
  apply p878v_powerSeries_analytic _ R hR
  simpa only [Complex.norm_real] using p878v_realCoeff_summable a b C R hC hR hCR ha hb j

theorem p878v_holoMoment_real (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ)
    (t : ℝ) (ht : |t| ≤ R) :
    p878v_holoMoment a b j (t:ℂ) = (p878v_normalizedMoment a b j t:ℂ) := by
  have hs := p878v_realCoeff_summable a b C R hC hR hCR ha hb j
  have h : Summable (fun k : ℕ => p878v_realCoeff a b j (k+2)*t^k) := by
    apply hs.of_norm_bounded
    intro k
    rw [norm_mul,norm_pow,Real.norm_eq_abs t]
    gcongr
  have hc := Complex.ofRealCLM.hasSum h.hasSum
  change p878v_holoMoment a b j (t:ℂ) = _
  unfold p878v_holoMoment p878v_normalizedMoment
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_pow] using hc.tsum_eq

theorem p878v_holoMoment_deriv_real_eventually (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      deriv (p878v_holoMoment a b j) (t:ℂ) =
        ((deriv (p878v_normalizedMoment a b j) t:ℝ):ℂ) := by
  have hC0 := p878v_holoMoment_analytic a b C R hC hR hCR ha hb j
  have hF0 := p878v_normalizedMoment_analytic a b C R hC hR hCR ha hb j
  have hcast : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
    simpa using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))
  have hCastAnalytic := hcast.eventually hC0.eventually_analyticAt
  have ho : IsOpen {t : ℝ | |t| < R} := isOpen_lt continuous_abs continuous_const
  have h0 : (0:ℝ) ∈ {t : ℝ | |t| < R} := by simpa using hR
  filter_upwards [hCastAnalytic,hF0.eventually_analyticAt,ho.mem_nhds h0] with t htC htF ht
  have hCder := htC.differentiableAt.hasDerivAt
  have hC' := (hCder.hasFDerivAt.restrictScalars ℝ).comp t Complex.ofRealCLM.hasFDerivAt
  have hc : HasDerivAt (fun r : ℝ => p878v_holoMoment a b j (r:ℂ))
      (deriv (p878v_holoMoment a b j) (t:ℂ)) t := by
    simpa [Function.comp_def] using hC'.hasDerivAt
  have hFder := htF.differentiableAt.hasDerivAt
  have hf := (Complex.ofRealCLM.hasFDerivAt.comp t hFder.hasFDerivAt).hasDerivAt
  have hf' : HasDerivAt (fun r : ℝ => (p878v_normalizedMoment a b j r:ℂ))
      ((deriv (p878v_normalizedMoment a b j) t:ℝ):ℂ) t := by
    simpa [Function.comp_def] using hf
  have he : (fun r : ℝ => p878v_holoMoment a b j (r:ℂ)) =ᶠ[𝓝 t]
      (fun r : ℝ => (p878v_normalizedMoment a b j r:ℂ)) := by
    filter_upwards [ho.mem_nhds ht] with r hr
    exact p878v_holoMoment_real a b C R hC hR hCR ha hb j r (le_of_lt hr)
  exact hc.deriv.symm.trans (he.deriv_eq.trans hf'.deriv)

def p878v_holoVariance (a b : ℕ → ℝ) (z : ℂ) : ℂ :=
  p878v_holoMoment a b 2 z - z^2*(p878v_holoMoment a b 1 z)^2

def p878v_holoRate (a b : ℕ → ℝ) (z : ℂ) : ℂ :=
  2*p878v_holoMoment a b 1 z + z*deriv (p878v_holoMoment a b 1) z

def p878v_holoDeficit (a b : ℕ → ℝ) (z : ℂ) : ℂ :=
  1-(p878v_holoRate a b z)^2/(4*(b 1:ℂ)^2*p878v_holoVariance a b z)

theorem p878v_holoDeficit_analytic (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0) :
    AnalyticAt ℂ (p878v_holoDeficit a b) 0 := by
  have h1 := p878v_holoMoment_analytic a b C R hC hR hCR ha hb 1
  have h2 := p878v_holoMoment_analytic a b C R hC hR hCR ha hb 2
  have hV : AnalyticAt ℂ (p878v_holoVariance a b) 0 := h2.sub ((analyticAt_id.pow 2).mul (h1.pow 2))
  have hK : AnalyticAt ℂ (p878v_holoRate a b) 0 :=
    ((analyticAt_const (v:=(2:ℂ))).mul h1).add (analyticAt_id.mul h1.deriv)
  have hz : p878v_holoVariance a b 0 = (b 1:ℂ)^2 := by
    have h := p878v_holoMoment_real a b C R hC hR hCR ha hb 2 0 (by simpa using hR.le)
    simpa [p878v_holoVariance,p878v_normalizedMoment_zero a b 2 (by decide)] using h
  have hb' : (b 1:ℂ) ≠ 0 := by exact_mod_cast hb1
  have hd : (4*(b 1:ℂ)^2)*p878v_holoVariance a b 0 ≠ 0 := by
    rw [hz]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb')) (pow_ne_zero _ hb')
  exact analyticAt_const.sub ((hK.pow 2).div (analyticAt_const.mul hV) hd)

theorem p878v_holoDeficit_real_eventually (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    ∀ᶠ t : ℝ in 𝓝 0,
      p878v_holoDeficit a b (t:ℂ) = (p878v_extendedDeficit a b t:ℂ) := by
  have ho : IsOpen {t : ℝ | |t| < R} := isOpen_lt continuous_abs continuous_const
  have h0 : (0:ℝ) ∈ {t : ℝ | |t| < R} := by simpa using hR
  have hd := p878v_holoMoment_deriv_real_eventually a b C R hC hR hCR ha hb 1
  filter_upwards [ho.mem_nhds h0,hd] with t ht hder
  unfold p878v_holoDeficit p878v_holoRate p878v_holoVariance p878v_extendedDeficit
    p878v_normalizedRate p878v_normalizedVariance
  rw [p878v_holoMoment_real a b C R hC hR hCR ha hb 1 t (le_of_lt ht),
    p878v_holoMoment_real a b C R hC hR hCR ha hb 2 t (le_of_lt ht),hder]
  push_cast
  rfl

theorem p878v_holomorphic_removable (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = 0 ∧
      ∀ᶠ t : ℝ in 𝓝[≠] 0, D (t:ℂ) = (p878_deficit a b t:ℂ) := by
  have he := p878v_holoDeficit_real_eventually a b C R hC hR hCR ha hb
  refine ⟨p878v_holoDeficit a b,p878v_holoDeficit_analytic a b C R hC hR hCR ha hb hb1,?_,?_⟩
  · have h := mem_of_mem_nhds he
    simpa [p878v_extendedDeficit_zero a b hb1] using h
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      p878v_extendedDeficit_agrees a b C R hC hR hCR ha hb hb1] with t ht ht'
    rw [ht,ht']

#print axioms p878v_holoMoment_analytic
#print axioms p878v_holoMoment_real
#print axioms p878v_holoMoment_deriv_real_eventually
#print axioms p878v_holoDeficit_analytic
#print axioms p878v_holoDeficit_real_eventually
#print axioms p878v_holomorphic_removable
end
end Lanzarini
