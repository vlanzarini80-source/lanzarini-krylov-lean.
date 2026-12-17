import P87_8za_ScalarWalkCoupling
open scoped BigOperators
namespace Lanzarini
noncomputable section

-- Two matrices differing only on diagonals from m onward agree on any
-- term not using one of these diagonal stays.
theorem p878za_pathTerm_congr_tail {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (m : ℕ) (hAB : ∀ i j, i ≠ j ∨ i.val < m → A i j = B i j)
    (z j : Fin N) (k : ℕ) (u : Fin k → Fin N)
    (hno : ¬ ∃ q < k, m ≤ (p878y_pathVertices j u q).val ∧
      p878y_pathVertices j u q = p878y_pathVertices j u (q+1)) :
    p878y_pathTerm A z k j u = p878y_pathTerm B z k j u := by
  rw [p878y_pathTerm_monomial,p878y_pathTerm_monomial]
  split
  · unfold p878y_walkMonomial
    apply Finset.prod_congr rfl
    intro q hq
    apply hAB
    by_contra hn
    push_neg at hn
    apply hno
    exact ⟨q,Finset.mem_range.mp hq,by rw [← hn.1]; exact hn.2,hn.1.symm⟩
  · rfl

-- The entire paired monomial, not only its degree estimate, is
-- insensitive to changes of all diagonals at depth ≥ m below total degree 2m.
theorem p878za_scalarTerm_tail_independent {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hB : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → B i j = 0)
    (m : ℕ) (hAB : ∀ i j, i ≠ j ∨ i.val < m → A i j = B i j)
    (z i j : Fin N) (hz : z.val=0) (k l : ℕ)
    (u : Fin k → Fin N) (v : Fin l → Fin N)
    (hshort : k+l < 2*m) :
    p878za_scalarTerm A z i j k l u v = p878za_scalarTerm B z i j k l u v := by
  by_cases hd : ∃ n, m ≤ n ∧ ((i.val=n ∧ j.val=n) ∨
      (∃ h < k, (p878y_pathVertices i u h).val=n ∧
        (p878y_pathVertices i u (h+1)).val=n) ∨
      (∃ h < l, (p878y_pathVertices j v h).val=n ∧
        (p878y_pathVertices j v (h+1)).val=n))
  · obtain ⟨n,hn,hdef⟩ := hd
    rw [p878za_scalarTerm_defect_zero A hA z i j hz k l n u v (by omega) hdef,
      p878za_scalarTerm_defect_zero B hB z i j hz k l n u v (by omega) hdef]
  · have hc : A i j = B i j := by
      apply hAB
      by_contra hn
      push_neg at hn
      apply hd
      exact ⟨i.val,hn.2,Or.inl ⟨rfl,by rw [← hn.1]⟩⟩
    have hu : p878y_pathTerm A z k i u = p878y_pathTerm B z k i u := by
      apply p878za_pathTerm_congr_tail A B m hAB
      rintro ⟨q,hq,hqm,he⟩
      apply hd
      exact ⟨(p878y_pathVertices i u q).val,hqm,Or.inr (Or.inl
        ⟨q,hq,rfl,by rw [← he]⟩)⟩
    have hv : p878y_pathTerm A z l j v = p878y_pathTerm B z l j v := by
      apply p878za_pathTerm_congr_tail A B m hAB
      rintro ⟨q,hq,hqm,he⟩
      apply hd
      exact ⟨(p878y_pathVertices j v q).val,hqm,Or.inr (Or.inr
        ⟨q,hq,rfl,by rw [← he]⟩)⟩
    simp only [p878za_scalarTerm,hc,hu,hv]

-- In particular the actual matrix coefficient of the scalar form has
-- exact simultaneous tail independence, with arbitrary endpoint weights.
theorem p878za_scalar_coefficient_tail_independent {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hB : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → B i j = 0)
    (m : ℕ) (hAB : ∀ i j, i ≠ j ∨ i.val < m → A i j = B i j)
    (z : Fin N) (hz : z.val=0) (k l : ℕ) (W : Fin N → Fin N → ℂ)
    (hshort : k+l < 2*m) :
    (∑ i : Fin N, ∑ j : Fin N, W i j * (star ((A^k) i z) * A i j * ((A^l) j z))) =
    (∑ i : Fin N, ∑ j : Fin N, W i j * (star ((B^k) i z) * B i j * ((B^l) j z))) := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [p878za_scalarTerm_expansion,p878za_scalarTerm_expansion]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  exact p878za_scalarTerm_tail_independent A B hA hB m hAB z i j hz k l u v hshort

#print axioms p878za_pathTerm_congr_tail
#print axioms p878za_scalarTerm_tail_independent
#print axioms p878za_scalar_coefficient_tail_independent
end
end Lanzarini
