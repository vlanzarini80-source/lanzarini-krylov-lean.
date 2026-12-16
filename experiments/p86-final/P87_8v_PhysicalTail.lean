import P87_8v_PhysicalClosure
import P87_8v_ProjectorTail
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878v_physical_tail (a b : ℕ → ℝ)
    (C R : ℝ) (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
    ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
      (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x = U t (U r x)) ∧
      (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
        ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
          y=(-Complex.I) • (p871_minimal a b).closure v) ∧
      (∀ s : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ R → ∀ N : ℕ, s ≤ N → 1 ≤ N →
        ‖p878u_tailProj N (U t (p871_powerL2 a b s))‖ ≤
          B*(N:ℝ)^(s+1)*(3*C*R)^(N-s)) := by
  obtain ⟨U,h0,hadd,hgen,hU⟩ := p878v_physical_group_exists a b C hC ha hb hp
  refine ⟨U,h0,hadd,hgen,?_⟩
  intro s
  obtain ⟨B,hB,h⟩ := p878v_projector_exact_tail a b C R hC hR hCR ha hb s
  refine ⟨B,hB,?_⟩
  intro t ht N hs hN
  have ht' : 3*C*|t| < 1 := (mul_le_mul_of_nonneg_left ht (by positivity)).trans_lt hCR
  rw [hU t s ht']
  exact h (t:ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs] using ht) N hs hN

#print axioms p878v_physical_tail
end
end Lanzarini
