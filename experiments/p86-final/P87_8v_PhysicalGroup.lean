import P87_8u_GroupBridge
import P87_8v_GeneratorCore
import P87_8v_GeneratorClosure
import P87_8v_HolomorphicExtension
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878v_physical_group_exists (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
  ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
    (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x=U t (U r x)) ∧
    (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
        y=(-Complex.I) • (p871_minimal a b).closure v) ∧
    (∀ t k, 3*C*|t|<1 → U t (p871_powerL2 a b k) = p873_series a b (t:ℂ) k) := by
  obtain ⟨U,h0,hadd,hU⟩ := p878v_unitary_group_exists a b C hC ha hb hp
  refine ⟨U,h0,hadd,?_,hU⟩
  intro x y
  constructor
  · intro hy
    exact p878v_generator_reverse (p871_minimal a b) p872_dense_domain
      (p872_essentially_selfAdjoint_linear a b C hC hp hb) U h0
      (fun z => p878v_group_core_derivative a b C hC ha hb hp U hU z) x y hy
  · rintro ⟨v,hv,hy⟩
    rw [← hv,hy]
    exact p878v_generator_forward (p871_minimal a b) (p872_minimal_closable a b) U h0
      (fun z t => p878v_group_core_derivative_at a b C hC ha hb hp U hadd hU z t) v

theorem p878v_physicalDeficit_removable (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
  ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
    (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x=U t (U r x)) ∧
    (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
        y=(-Complex.I) • (p871_minimal a b).closure v) ∧
    (∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=0 ∧
      ∀ᶠ t : ℝ in 𝓝[≠] 0, D (t:ℂ)=(p878u_groupDeficit a b U t:ℂ)) := by
  obtain ⟨U,h0,hadd,hgen,hU⟩ := p878v_physical_group_exists a b C hC ha hb hp
  have hb1 : b 1 ≠ 0 := ne_of_gt (hp 0)
  obtain ⟨D,hD,hDz,hDe⟩ := p878v_holomorphic_removable a b C R hC hR hCR ha hb hb1
  refine ⟨U,h0,hadd,hgen,D,hD,hDz,?_⟩
  filter_upwards [hDe,(p878u_groupDeficit_eventually a b C hC ha hb hp U h0 hadd hgen).filter_mono nhdsWithin_le_nhds] with t ht he
  rw [ht,he]

#print axioms p878v_physical_group_exists
#print axioms p878v_physicalDeficit_removable
end
end Lanzarini
