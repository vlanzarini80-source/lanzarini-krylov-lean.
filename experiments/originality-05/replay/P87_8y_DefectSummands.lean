import P87_8y_MatrixWalkExpansion
open scoped BigOperators
namespace Lanzarini
noncomputable section

-- In the actual finite expansion, every offending term is identically zero below the threshold.
theorem p878y_matrix_power_defect_term_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z j : Fin N) (hz : z.val = 0) (k i n : ℕ) (w : Fin k → Fin N)
    (hshort : k < n+1+(n-j.val)+(j.val-n)) (hi : i < k)
    (hn : (p878y_pathVertices j w i).val = n)
    (hn' : (p878y_pathVertices j w (i+1)).val = n) :
    p878y_pathTerm A z k j w = 0 := by
  by_contra he
  exact (not_le_of_gt hshort) (p878y_matrix_power_term_distance A hband z j hz k i n w he hi hn hn')

theorem p878y_matrix_power_defect_subsum_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z j : Fin N) (hz : z.val = 0) (k n : ℕ)
    (hshort : k < n+1+(n-j.val)+(j.val-n)) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin N =>
      ∃ i < k, (p878y_pathVertices j w i).val = n ∧
        (p878y_pathVertices j w (i+1)).val = n),
      p878y_pathTerm A z k j w) = 0 := by
  apply Finset.sum_eq_zero
  intro w hw
  obtain ⟨i,hi,hn,hn'⟩ := (Finset.mem_filter.mp hw).2
  exact p878y_matrix_power_defect_term_zero A hband z j hz k i n w hshort hi hn hn'

-- Exact coefficient independence when only the specified diagonal is changed.
theorem p878y_matrix_power_single_defect_locality {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hB : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → B i j = 0)
    (n : ℕ) (hAB : ∀ i j, i ≠ j ∨ i.val ≠ n → A i j = B i j)
    (z j : Fin N) (hz : z.val = 0) (k : ℕ)
    (hshort : k < n+1+(n-j.val)+(j.val-n)) : (A^k) j z = (B^k) j z := by
  rw [p878y_matrix_power_walk_expansion,p878y_matrix_power_walk_expansion]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hs : ∃ i < k, (p878y_pathVertices j w i).val = n ∧
        (p878y_pathVertices j w (i+1)).val = n
  · obtain ⟨i,hi,hn,hn'⟩ := hs
    rw [p878y_matrix_power_defect_term_zero A hA z j hz k i n w hshort hi hn hn',
      p878y_matrix_power_defect_term_zero B hB z j hz k i n w hshort hi hn hn']
  · rw [p878y_pathTerm_monomial,p878y_pathTerm_monomial]
    split
    · unfold p878y_walkMonomial
      apply Finset.prod_congr rfl
      intro i hi
      apply hAB
      by_contra hn
      push_neg at hn
      apply hs
      exact ⟨i,Finset.mem_range.mp hi,(congrArg Fin.val hn.1).symm.trans hn.2,hn.2⟩
    · rfl

theorem p878y_matrix_power_repeated_defect_subsum_zero {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z j : Fin N) (hz : z.val = 0) (m : ℕ) (hj : j.val = m) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin (m+1) → Fin N =>
      2 ≤ ((Finset.range (m+1)).filter (fun i =>
        (p878y_pathVertices j w i).val = m ∧
        (p878y_pathVertices j w (i+1)).val = m)).card),
      p878y_pathTerm A z (m+1) j w) = 0 := by
  apply Finset.sum_eq_zero
  intro w hw
  by_contra hne
  have hb := p878y_matrix_power_term_no_second A hband z j hz m hj w hne
  have h₂ := (Finset.mem_filter.mp hw).2
  omega

#print axioms p878y_matrix_power_defect_term_zero
#print axioms p878y_matrix_power_defect_subsum_zero
#print axioms p878y_matrix_power_single_defect_locality
#print axioms p878y_matrix_power_repeated_defect_subsum_zero
end
end Lanzarini
