import P87_8w_ComplexIdentity
import P87_8v_AllOrders
open Filter Asymptotics
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

def p878w_productVariance (a b : ℕ → ℝ) (z : ℂ) : ℂ :=
  p878w_productMoment a b 2 z - (p878w_productMoment a b 1 z)^2

def p878w_productDeficit (a b : ℕ → ℝ) (z : ℂ) : ℂ :=
  1 - (deriv (p878w_productMoment a b 1) z)^2 /
    (4*(b 1:ℂ)^2*p878w_productVariance a b z)

theorem p878w_productVariance_factor (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    p878w_productVariance a b =ᶠ[𝓝 0] (fun z : ℂ => z^2*p878v_holoVariance a b z) := by
  filter_upwards [p878w_productMoment_factor a b C R S hC hR hRS hCS ha hb 1 (by decide),
    p878w_productMoment_factor a b C R S hC hR hRS hCS ha hb 2 (by decide)] with z h1 h2
  unfold p878w_productVariance p878v_holoVariance
  rw [h1,h2]
  ring

theorem p878w_productRate_factor (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    deriv (p878w_productMoment a b 1) =ᶠ[𝓝 0] (fun z : ℂ => z*p878v_holoRate a b z) := by
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  have hA := p878v_holoMoment_analytic a b C R hC hR hCR ha hb 1
  filter_upwards [(p878w_productMoment_factor a b C R S hC hR hRS hCS ha hb 1 (by decide)).eventuallyEq_nhds,
    hA.eventually_analyticAt] with z hz hA'
  rw [hz.deriv_eq]
  have h := ((hasDerivAt_id z).pow 2).mul hA'.differentiableAt.hasDerivAt
  change deriv (id ^ 2 * p878v_holoMoment a b 1) z = _
  rw [h.deriv]
  simp only [id_eq, Pi.mul_apply, Pi.pow_apply]
  unfold p878v_holoRate
  ring

theorem p878w_productVariance_nonzero_normalized (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0) :
    ∀ᶠ z : ℂ in 𝓝 0, p878v_holoVariance a b z ≠ 0 := by
  have h1 := p878v_holoMoment_analytic a b C R hC hR hCR ha hb 1
  have h2 := p878v_holoMoment_analytic a b C R hC hR hCR ha hb 2
  have hV : AnalyticAt ℂ (p878v_holoVariance a b) 0 :=
    h2.sub ((analyticAt_id.pow 2).mul (h1.pow 2))
  have hz : p878v_holoVariance a b 0 = (b 1:ℂ)^2 := by
    have h := p878v_holoMoment_real a b C R hC hR hCR ha hb 2 0 (by simpa using hR.le)
    simpa [p878v_holoVariance,p878v_normalizedMoment_zero a b 2 (by decide)] using h
  exact hV.continuousAt.eventually_ne (by rw [hz]; exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb1))

theorem p878w_manuscript_deficit_eq (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0) :
    p878w_productDeficit a b =ᶠ[𝓝[≠] 0] p878v_holoDeficit a b := by
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  filter_upwards [(p878w_productVariance_factor a b C R S hC hR hRS hCS ha hb).filter_mono nhdsWithin_le_nhds,
    (p878w_productRate_factor a b C R S hC hR hRS hCS ha hb).filter_mono nhdsWithin_le_nhds,
    (p878w_productVariance_nonzero_normalized a b C R hC hR hCR ha hb hb1).filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ z : ℂ in 𝓝[≠] 0, z ∈ ({0}:Set ℂ)ᶜ)] with z hV hK hn hz
  have hz' : z ≠ 0 := by simpa using hz
  have hb' : (b 1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb1
  unfold p878w_productDeficit p878v_holoDeficit
  rw [hV,hK]
  field_simp [hz',hb',hn]

theorem p878w_manuscript_deficit_flat (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0)
    (horders : ∀ n : ℕ, p878_deficit a b =O[𝓝[≠] 0] (fun t : ℝ => t^n)) :
    (∀ᶠ z : ℂ in 𝓝 0, p878v_holoDeficit a b z = 0) ∧
    (∀ᶠ z : ℂ in 𝓝[≠] 0, p878w_productDeficit a b z = 0) := by
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  have hA := p878v_holoDeficit_analytic a b C R hC hR hCR ha hb hb1
  have hreal := p878v_physicalDeficit_flat_zero a b C R hC hR hCR ha hb hb1 horders
  have he := p878v_holoDeficit_real_eventually a b C R hC hR hCR ha hb
  have he' := p878v_extendedDeficit_agrees a b C R hC hR hCR ha hb hb1
  have hZ : ∀ᶠ t : ℝ in 𝓝[≠] 0, p878v_holoDeficit a b (t:ℂ) = (0:ℂ) := by
    filter_upwards [hreal,he.filter_mono nhdsWithin_le_nhds,he'] with t ht he1 he2
    rw [he1,← he2,ht]
    simp
  have h := (hA.frequently_zero_iff_eventually_zero).mp (p878w_ofReal_punctured.frequently hZ.frequently)
  refine ⟨h,?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,p878w_manuscript_deficit_eq a b C R S hC hR hRS hCS ha hb hb1] with z h1 h2
  rw [h2,h1]

#print axioms p878w_productVariance_factor
#print axioms p878w_productRate_factor
#print axioms p878w_productVariance_nonzero_normalized
#print axioms p878w_manuscript_deficit_eq
#print axioms p878w_manuscript_deficit_flat
end
end Lanzarini
