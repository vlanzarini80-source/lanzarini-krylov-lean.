import P87_8v_AllOrders
open Filter Asymptotics
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878w_all_orders_sequence (D : ℝ → ℝ) (a b : ℕ → ℝ) (hb0 : b 0 = 0)
    (hrig : ∀ r : ℕ, (D =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) →
      (∀ j ≤ r+3, a j = a 0) ∧
      (∀ l ≤ r, b (l+3)^2 - 3*b (l+2)^2 + 3*b (l+1)^2 - b l^2 = 0))
    (horders : ∀ n : ℕ, D =O[𝓝[≠] 0] (fun t : ℝ => t^n)) :
    (∀ n, a n = a 0) ∧
    (∀ n, b (n+3)^2 - 3*b (n+2)^2 + 3*b (n+1)^2 - b n^2 = 0) ∧
    (∃ A B : ℝ, ∀ n : ℕ, b n^2 = A*(n:ℝ)^2+B*(n:ℝ)) := by
  have ha : ∀ n, a n = a 0 := fun n => (hrig n (horders (2*n+8))).1 n (by omega)
  have hb : ∀ n, b (n+3)^2 - 3*b (n+2)^2 + 3*b (n+1)^2 - b n^2 = 0 :=
    fun n => (hrig n (horders (2*n+8))).2 n le_rfl
  exact ⟨ha,hb,p878v_quadratic_from_third_difference (fun n => b n^2) (by simp [hb0]) hb⟩

theorem p878w_physical_taylor_flat_orders (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0)
    (hflat : ∀ k, iteratedDeriv k (p878v_extendedDeficit a b) 0 = 0) :
    ∀ n : ℕ, p878_deficit a b =O[𝓝[≠] 0] (fun t : ℝ => t^n) := by
  have hz := p878v_analytic_flat_zero (p878v_extendedDeficit a b)
    (p878v_extendedDeficit_analytic a b C R hC hR hCR ha hb hb1) hflat
  have he := p878v_extendedDeficit_agrees a b C R hC hR hCR ha hb hb1
  have hD : p878_deficit a b =ᶠ[𝓝[≠] 0] (fun _ : ℝ => 0) := by
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds,he] with t ht he'
    rw [he',ht]
  intro n
  apply Asymptotics.IsBigO.of_bound 0
  filter_upwards [hD] with t ht
  simp [ht]

#print axioms p878w_all_orders_sequence
#print axioms p878w_physical_taylor_flat_orders
end
end Lanzarini
