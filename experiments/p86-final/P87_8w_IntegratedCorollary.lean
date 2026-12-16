import P87_8w_AllOrdersCore
import P87_8w_ManuscriptDeficit
import P87_8v_PhysicalTheorems
open Filter Asymptotics
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

-- Raccordo con la rigidità a profondità arbitraria del manoscritto.
-- Compilazione integrata necessaria per gli import finiti originali.
theorem p878w_original_corollary (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) (hb0 : b 0 = 0)
    (horders : ∀ n : ℕ, p878_deficit a b =O[𝓝[≠] 0] (fun t : ℝ => t^n)) :
    (∀ n, a n=a 0) ∧
    (∀ n, b (n+3)^2 - 3*b (n+2)^2 + 3*b (n+1)^2 - b n^2 = 0) ∧
    (∃ A B : ℝ, ∀ n : ℕ, b n^2=A*(n:ℝ)^2+B*(n:ℝ)) ∧
    (∀ᶠ t : ℝ in 𝓝[≠] 0, p878_deficit a b t=0) ∧
    (∀ᶠ z : ℂ in 𝓝 0, p878v_holoDeficit a b z=0) ∧
    (∀ᶠ z : ℂ in 𝓝[≠] 0, p878w_productDeficit a b z=0) := by
  have hb1 : b 1 ≠ 0 := ne_of_gt (hp 0)
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  have hi (n : ℕ) : p878_incoming b n = b n := by
    by_cases hn : n=0
    · simp [p878_incoming,hn,hb0]
    · simp [p878_incoming,hn]
  have hr (r : ℕ) (h : p878_deficit a b =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) :
      (∀ j ≤ r+3, a j=a 0) ∧
      (∀ l ≤ r, b (l+3)^2 - 3*b (l+2)^2 + 3*b (l+1)^2 - b l^2 = 0) := by
    obtain ⟨hA,hB⟩ := (p878u_local91 r a b C hC ha hb hp).mp h
    refine ⟨hA,?_⟩
    intro l hl
    simpa only [p878_omega,hi] using hB l hl
  obtain ⟨hA,hB,hQ⟩ := p878w_all_orders_sequence (p878_deficit a b) a b hb0 hr horders
  have hreal := p878v_physicalDeficit_flat_zero a b C R hC hR hCR ha hb hb1 horders
  obtain ⟨hc,hm⟩ := p878w_manuscript_deficit_flat a b C R S hC hR hRS hCS ha hb hb1 horders
  exact ⟨hA,hB,hQ,hreal,hc,hm⟩

theorem p878w_original_corollary_taylor (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) (hb0 : b 0 = 0)
    (hflat : ∀ k, iteratedDeriv k (p878v_extendedDeficit a b) 0 = 0) :
    (∀ n, a n=a 0) ∧
    (∀ n, b (n+3)^2 - 3*b (n+2)^2 + 3*b (n+1)^2 - b n^2 = 0) ∧
    (∃ A B : ℝ, ∀ n : ℕ, b n^2=A*(n:ℝ)^2+B*(n:ℝ)) ∧
    (∀ᶠ t : ℝ in 𝓝[≠] 0, p878_deficit a b t=0) ∧
    (∀ᶠ z : ℂ in 𝓝 0, p878v_holoDeficit a b z=0) ∧
    (∀ᶠ z : ℂ in 𝓝[≠] 0, p878w_productDeficit a b z=0) := by
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  apply p878w_original_corollary a b C R S hC hR hRS hCS ha hb hp hb0
  exact p878w_physical_taylor_flat_orders a b C R hC hR hCR ha hb (ne_of_gt (hp 0)) hflat

#print axioms p878w_original_corollary
#print axioms p878w_original_corollary_taylor
end
end Lanzarini
