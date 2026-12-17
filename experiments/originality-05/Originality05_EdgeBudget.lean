import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega
namespace Lanzarini.Originality05
open scoped BigOperators

-- The positivity of one ascent on each earlier edge and the total
-- ascent budget yield the multiplicity estimate. The path-to-budget
-- identification is a separate lemma, not an implicit assumption.
theorem edge_multiplicity_budget (p j : ℕ) (n : ℕ → ℕ)
    (hj : 1 ≤ j) (hpos : ∀ i ∈ Finset.range (j-1), 1 ≤ n (i+1))
    (hbudget : (∑ i ∈ Finset.range (j-1), n (i+1)) + n j ≤ p) :
    n j ≤ p-j+1 := by
  have h : j-1 ≤ ∑ i ∈ Finset.range (j-1), n (i+1) := by
    calc
      j-1 = ∑ _i ∈ Finset.range (j-1), (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum hpos
  omega

#print axioms edge_multiplicity_budget
end Lanzarini.Originality05
