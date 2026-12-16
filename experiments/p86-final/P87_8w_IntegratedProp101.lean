import P87_8w_Prop101Analytic
import P87_8v_PhysicalTheorems
open Filter Asymptotics
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878w_integrated_prop101 (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
    ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
      (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x = U t (U r x)) ∧
      (∀ x, Continuous (fun t : ℝ => U t x)) ∧
      (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
        ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
          y=(-Complex.I) • (p871_minimal a b).closure v) ∧
      (∀ t k, 3*C*|t|<1 → U t (p871_powerL2 a b k) = p873_series a b (t:ℂ) k) ∧
      (∀ s : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ R → ∀ N : ℕ, s ≤ N → 1 ≤ N →
        ‖p878u_tailProj N (U t (p871_powerL2 a b s))‖ ≤
          B*(N:ℝ)^(s+1)*(3*C*R)^(N-s)) ∧
      (∀ j t, 3*C*|t| < 1 → p878w_productMoment a b j (t:ℂ) = (p878u_groupMoment a b U j t:ℂ)) ∧
      (∀ j s t, |t| < R →
        Tendsto (fun N => ∑ n ∈ Finset.range N,
          iteratedDeriv s (fun r : ℝ => (n:ℝ)^j*‖U r (p871_powerL2 a b 0) n‖^2) t)
          atTop (𝓝 (iteratedDeriv s (p878u_groupMoment a b U j) t))) ∧
      (∀ j s z, ‖z‖ < R →
        Tendsto (fun N => ∑ n ∈ Finset.range N, iteratedDeriv s (p878w_productTerm a b j n) z)
          atTop (𝓝 (iteratedDeriv s (p878w_productMoment a b j) z))) ∧
      (∀ j z, 0 < j → 3*C*‖z‖ < 1 →
        p878w_productMoment a b j z = z^2*p878v_holoMoment a b j z) ∧
      (∀ s p : ℕ, TendstoUniformlyOn
        (fun N (t : ℝ) => ∑ n ∈ Finset.range N, (n:ℝ)^p *
          ‖iteratedDeriv s (fun r : ℝ => U r (p871_powerL2 a b 0) n) t‖^2)
        (fun t : ℝ => ∑' n : ℕ, (n:ℝ)^p *
          ‖iteratedDeriv s (fun r : ℝ => U r (p871_powerL2 a b 0) n) t‖^2)
        atTop (Metric.closedBall (0:ℝ) R)) ∧
      (∀ r : ℕ, (∀ j ≤ r+2, a j = a 0) → (∀ l < r, p878_omega b l = 0) →
        (fun t => p878u_groupDeficit a b U t - p878_paperCoefficient a b r*t^(2*r+6))
          =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) ∧
      (∀ r : ℕ, (p878u_groupDeficit a b U =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) ↔
        (∀ j ≤ r+3, a j = a 0) ∧ (∀ l ≤ r, p878_omega b l = 0)) ∧
      (∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=0 ∧
        (∀ᶠ t : ℝ in 𝓝[≠] 0, D (t:ℂ)=(p878u_groupDeficit a b U t:ℂ)) ∧
        (p878w_productDeficit a b =ᶠ[𝓝[≠] 0] D)) := by
  obtain ⟨U,h0,hadd,hcont,hgen,hU,htail,hm,hreal,hcomplex,hdisc,hweighted,hD⟩ :=
    p878w_prop101_analytic a b C R S hC hR hRS hCS ha hb hp
  refine ⟨U,h0,hadd,hcont,hgen,hU,htail,hm,hreal,hcomplex,hdisc,hweighted,?_,?_,hD⟩
  · intro r
    exact p878u_group81 r a b C hC ha hb hp U h0 hadd hgen
  · intro r
    exact p878u_group91 r a b C hC ha hb hp U h0 hadd hgen

#print axioms p878w_integrated_prop101
end
end Lanzarini
