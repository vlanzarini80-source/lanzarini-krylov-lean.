import P87_2_SelfAdjointCorollary
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

def p873_series (a b : ℕ → ℝ) (z : ℂ) (s : ℕ) : p871_L2 :=
  ∑' k : ℕ, (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+s))

theorem p873_graph_term (a b : ℕ → ℝ) (z : ℂ) (s k : ℕ) :
    (((( -Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+s)),
      (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+(s+1)))) ∈
      (p871_minimal a b).closure.graph := by
  have h : (p871_powerL2 a b (k+s), p871_powerL2 a b (k+s+1)) ∈
      (p871_minimal a b).graph :=
    (LinearPMap.mem_graph_iff _).mpr ⟨⟨_, p871_power_domain a b (k+s)⟩, rfl,
      p871_power_step a b (k+s)⟩
  exact LinearPMap.le_graph_of_le (p871_minimal a b).le_closure
    ((p871_minimal a b).graph.smul_mem _ h)

theorem p873_graph_series (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (s : ℕ) :
    (p873_series a b z s, p873_series a b z (s+1)) ∈ (p871_minimal a b).closure.graph := by
  let f : ℕ → p871_L2 × p871_L2 := fun k =>
    (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+s),
     ((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+(s+1)))
  have hs : HasSum f (p873_series a b z s, p873_series a b z (s+1)) :=
    (p871_shifted_series a b C hC ha hb z hz s).hasSum.prodMk
      (p871_shifted_series a b C hC ha hb z hz (s+1)).hasSum
  have hc : IsClosed (↑(p871_minimal a b).closure.graph : Set (p871_L2 × p871_L2)) :=
    (p872_minimal_closable a b).closure_isClosed
  apply hc.mem_of_tendsto hs.tendsto_sum_nat
  exact Filter.Eventually.of_forall (fun n => (p871_minimal a b).closure.graph.sum_mem
    (fun k _ => p873_graph_term a b z s k))

theorem p873_closure_series_action (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (s : ℕ) :
    ∃ x : (p871_minimal a b).closure.domain, x.val = p873_series a b z s ∧
      (p871_minimal a b).closure x = p873_series a b z (s+1) :=
  (LinearPMap.mem_graph_iff _).mp (p873_graph_series a b C hC ha hb z hz s)

theorem p873_graph_convergence (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (s : ℕ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      (((( -Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+s)),
       (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+(s+1)))))
      atTop (𝓝 (p873_series a b z s, p873_series a b z (s+1))) :=
  ((p871_shifted_series a b C hC ha hb z hz s).hasSum.prodMk
    (p871_shifted_series a b C hC ha hb z hz (s+1)).hasSum).tendsto_sum_nat

theorem p873_selfAdjoint_graph_series (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (s : ℕ) :
    IsSelfAdjoint (p871_minimal a b).closure ∧
      (p873_series a b z s, p873_series a b z (s+1)) ∈ (p871_minimal a b).closure.graph :=
  ⟨p872_jacobi_closure_selfAdjoint a b hp (p871_carleman_divergence b C hC hp hb),
    p873_graph_series a b C hC ha hb z hz s⟩

#print axioms p873_graph_convergence
#print axioms p873_selfAdjoint_graph_series
#print axioms p873_graph_term
#print axioms p873_graph_series
#print axioms p873_closure_series_action
end
end Lanzarini
