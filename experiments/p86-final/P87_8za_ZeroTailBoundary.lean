import P87_8v_PhysicalTail
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

-- The exact endpoint excluded in the manuscript's tail estimate.
theorem p878za_tailProj_zero (x : p871_L2) : p878u_tailProj 0 x = x := by
  apply lp.ext
  funext n
  change (if 0 ≤ n then x n else 0) = x n
  simp

theorem p878za_initial_norm (a b : ℕ → ℝ) : ‖p871_powerL2 a b 0‖ = 1 := by
  rw [p871_powerL2_sum]
  simp [p871_power,lp.norm_single]

-- Literal n=s=0, t=0 is impossible for every finite constant B.
theorem p878za_literal_tail_zero_counterexample (a b : ℕ → ℝ) (B q : ℝ)
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2) (h0 : ∀ x, U 0 x = x) :
    ¬ ‖p878u_tailProj 0 (U 0 (p871_powerL2 a b 0))‖ ≤
      B*(0:ℝ)^(0+1 : ℕ)*q^(0-0 : ℕ) := by
  rw [p878za_tailProj_zero,h0,p878za_initial_norm]
  norm_num

-- Correct global-in-index bound, retaining the already certified original
-- stronger estimate for all positive indices. This is a separate theorem;
-- the public manuscript is untouched.
theorem p878za_tail_boundary_complete (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
    ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
      (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x = U t (U r x)) ∧
      (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
        ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
          y=(-Complex.I) • (p871_minimal a b).closure v) ∧
      (∀ s : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ R → ∀ N : ℕ, s ≤ N →
        ‖p878u_tailProj N (U t (p871_powerL2 a b s))‖ ≤
          B*(max (N:ℝ) 1)^(s+1)*(3*C*R)^(N-s)) := by
  obtain ⟨U,h0,hadd,hgen,htail⟩ := p878v_physical_tail a b C R hC hR hCR ha hb hp
  refine ⟨U,h0,hadd,hgen,?_⟩
  intro s
  obtain ⟨B,hB,h⟩ := htail s
  refine ⟨max B 1,le_trans zero_le_one (le_max_right B 1),?_⟩
  intro t ht N hs
  by_cases hn : N=0
  · have hs0 : s=0 := by omega
    subst N
    subst s
    rw [p878za_tailProj_zero,(U t).norm_map,p878za_initial_norm]
    simpa using (le_max_right B 1)
  · have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    rw [max_eq_left hn1]
    apply (h t ht N hs (by omega)).trans
    gcongr
    exact le_max_left B 1

#print axioms p878za_tailProj_zero
#print axioms p878za_initial_norm
#print axioms p878za_literal_tail_zero_counterexample
#print axioms p878za_tail_boundary_complete
end
end Lanzarini
