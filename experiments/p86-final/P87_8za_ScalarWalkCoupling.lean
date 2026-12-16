import P87_8y_DefectSummands
import Mathlib.Data.Complex.Basic

open scoped BigOperators
namespace Lanzarini
noncomputable section

-- In a nonzero summand starting at site zero, endpoint displacement costs length.
theorem p878za_pathTerm_endpoint_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z j : Fin N) (hz : z.val=0) (k : ℕ) (w : Fin k → Fin N)
    (hne : p878y_pathTerm A z k j w ≠ 0) : j.val ≤ k := by
  rw [p878y_pathTerm_monomial] at hne
  split at hne
  next hstart =>
    have hs := p878y_nonzero_monomial_steps A hband _ k hne
    have h := p878y_walk_segment _ k hs 0 k (by omega)
    simp only [zero_add,hstart,hz] at h
    simpa [p878y_pathVertices] using h.1
  next => exact (hne rfl).elim

-- Scalar expectation monomial with two paths and the tridiagonal central factor.
def p878za_scalarTerm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (z i j : Fin N) (k l : ℕ) (u : Fin k → Fin N) (v : Fin l → Fin N) : ℂ :=
  star (p878y_pathTerm A z k i u) * A i j * p878y_pathTerm A z l j v

-- The two paths, their central factor, and all three defect locations are explicit.
theorem p878za_scalarTerm_defect_distance {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z i j : Fin N) (hz : z.val=0) (k l n : ℕ)
    (u : Fin k → Fin N) (v : Fin l → Fin N)
    (hne : p878za_scalarTerm A z i j k l u v ≠ 0)
    (hdef : (i.val=n ∧ j.val=n) ∨
      (∃ h < k, (p878y_pathVertices i u h).val=n ∧
        (p878y_pathVertices i u (h+1)).val=n) ∨
      (∃ h < l, (p878y_pathVertices j v h).val=n ∧
        (p878y_pathVertices j v (h+1)).val=n)) : 2*n ≤ k+l := by
  have hu : p878y_pathTerm A z k i u ≠ 0 := by
    intro he
    apply hne
    simp [p878za_scalarTerm,he]
  have hv : p878y_pathTerm A z l j v ≠ 0 := by
    intro he
    apply hne
    simp [p878za_scalarTerm,he]
  have hc : A i j ≠ 0 := by
    intro he
    apply hne
    simp [p878za_scalarTerm,he]
  have hi := p878za_pathTerm_endpoint_le A hband z i hz k u hu
  have hj := p878za_pathTerm_endpoint_le A hband z j hz l v hv
  have hnear : i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 := by
    by_contra hn
    exact hc (hband i j (by push_neg at hn; omega))
  rcases hdef with hcentral | hleft | hright
  · omega
  · obtain ⟨q,hq,hn,hn'⟩ := hleft
    have hd := p878y_matrix_power_term_distance A hband z i hz k q n u hu hq hn hn'
    omega
  · obtain ⟨q,hq,hn,hn'⟩ := hright
    have hd := p878y_matrix_power_term_distance A hband z j hz l q n v hv hq hn hn'
    omega

-- Exact vanishing below the minimum total degree, for each actual monomial.
theorem p878za_scalarTerm_defect_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z i j : Fin N) (hz : z.val=0) (k l n : ℕ)
    (u : Fin k → Fin N) (v : Fin l → Fin N)
    (hshort : k+l < 2*n)
    (hdef : (i.val=n ∧ j.val=n) ∨
      (∃ h < k, (p878y_pathVertices i u h).val=n ∧
        (p878y_pathVertices i u (h+1)).val=n) ∨
      (∃ h < l, (p878y_pathVertices j v h).val=n ∧
        (p878y_pathVertices j v (h+1)).val=n)) :
    p878za_scalarTerm A z i j k l u v = 0 := by
  by_contra hne
  exact (not_le_of_gt hshort)
    (p878za_scalarTerm_defect_distance A hband z i j hz k l n u v hne hdef)

-- Exact weighted scalar expectation coefficient as a sum over paired physical walks.
theorem p878za_scalarTerm_expansion {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (z i j : Fin N) (k l : ℕ) :
    star ((A^k) i z) * A i j * ((A^l) j z) =
      ∑ u : Fin k → Fin N, ∑ v : Fin l → Fin N, p878za_scalarTerm A z i j k l u v := by
  rw [p878y_matrix_power_walk_expansion,p878y_matrix_power_walk_expansion]
  rw [star_sum]
  simp only [p878za_scalarTerm,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

-- The sub-sum containing a specified diagonal factor is identically zero below 2n,
-- for arbitrary central scalar weights (including the anticommutator weights).
theorem p878za_scalar_defect_subsum_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z i j : Fin N) (hz : z.val=0) (k l n : ℕ) (W : ℂ)
    (hshort : k+l < 2*n) :
    (∑ p ∈ Finset.univ.filter (fun p : (Fin k → Fin N) × (Fin l → Fin N) =>
      (i.val=n ∧ j.val=n) ∨
      (∃ h < k, (p878y_pathVertices i p.1 h).val=n ∧
        (p878y_pathVertices i p.1 (h+1)).val=n) ∨
      (∃ h < l, (p878y_pathVertices j p.2 h).val=n ∧
        (p878y_pathVertices j p.2 (h+1)).val=n)),
      W * p878za_scalarTerm A z i j k l p.1 p.2) = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  rw [p878za_scalarTerm_defect_zero A hband z i j hz k l n p.1 p.2 hshort
      (Finset.mem_filter.mp hp).2, mul_zero]

#print axioms p878za_pathTerm_endpoint_le
#print axioms p878za_scalarTerm_defect_distance
#print axioms p878za_scalarTerm_defect_zero
#print axioms p878za_scalarTerm_expansion
#print axioms p878za_scalar_defect_subsum_zero
end
end Lanzarini
