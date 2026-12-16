import P87_8v_PhysicalClosure
import P87_8u_GroupBridge
open Filter Asymptotics
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

-- Joint physical transfer. The prior CI-certified finite-jet theorems are
-- imported rather than copied. Pending repository compilation.
theorem p878v_physical_theorems81_91 (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
    ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
      (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x = U t (U r x)) ∧
      (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
        ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
          y=(-Complex.I) • (p871_minimal a b).closure v) ∧
      (∀ r : ℕ, (∀ j ≤ r+2, a j = a 0) → (∀ l < r, p878_omega b l = 0) →
        (fun t => p878u_groupDeficit a b U t - p878_paperCoefficient a b r*t^(2*r+6))
          =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) ∧
      (∀ r : ℕ, (p878u_groupDeficit a b U =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) ↔
        (∀ j ≤ r+3, a j = a 0) ∧ (∀ l ≤ r, p878_omega b l = 0)) := by
  obtain ⟨U,h0,hadd,hgen,hU⟩ := p878v_physical_group_exists a b C hC ha hb hp
  refine ⟨U,h0,hadd,hgen,?_,?_⟩
  · intro r
    exact p878u_group81 r a b C hC ha hb hp U h0 hadd hgen
  · intro r
    exact p878u_group91 r a b C hC ha hb hp U h0 hadd hgen

#print axioms p878v_physical_theorems81_91
end
end Lanzarini
