import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace Lanzarini.Originality05
open scoped BigOperators

def signedSum (n : ℕ) (h : ℕ → ℤ) : ℤ :=
  ∑ r ∈ Finset.range (n+1), (-1 : ℤ)^r * (n.choose r : ℤ) * h r

-- A single Pascal step; two applications yield the signed second difference.
theorem signedSum_succ (n : ℕ) (h : ℕ → ℤ) :
    signedSum (n+1) h = signedSum n (fun r => h r - h (r+1)) := by
  unfold signedSum
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have split (r : ℕ) :
      (-1 : ℤ)^(r+1) * ((n+1).choose (r+1) : ℤ) * h (r+1) =
        (-1 : ℤ)^(r+1) * (n.choose r : ℤ) * h (r+1) +
        (-1 : ℤ)^(r+1) * (n.choose (r+1) : ℤ) * h (r+1) := by
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  simp_rw [split, Finset.sum_add_distrib]
  have shift : (∑ r ∈ Finset.range (n+1), (-1 : ℤ)^(r+1) * (n.choose (r+1) : ℤ) * h (r+1)) + h 0 =
      ∑ r ∈ Finset.range (n+1), (-1 : ℤ)^r * (n.choose r : ℤ) * h r := by
    have e : (∑ r ∈ Finset.range (n+2), (-1 : ℤ)^r * (n.choose r : ℤ) * h r) =
        ∑ r ∈ Finset.range (n+1), (-1 : ℤ)^r * (n.choose r : ℤ) * h r := by
      rw [Finset.sum_range_succ]
      simp
    rw [Finset.sum_range_succ'] at e
    simpa using e
  rw [add_assoc, shift, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_succ]
  ring

theorem signedSum_second_difference (n : ℕ) (h : ℕ → ℤ) :
    signedSum (n+1+1) h = signedSum n (fun r => h r - 2*h (r+1) + h (r+2)) := by
  rw [signedSum_succ, signedSum_succ]
  unfold signedSum
  apply Finset.sum_congr rfl
  intro r _
  have eq : h r - h (r+1) - (h (r+1) - h (r+1+1)) = h r - 2*h (r+1) + h (r+2) := by ring
  dsimp only
  rw [eq]

#print axioms signedSum_succ
#print axioms signedSum_second_difference
end Lanzarini.Originality05
