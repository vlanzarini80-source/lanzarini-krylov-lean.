import Originality05_Pascal
import Originality05_TurnLocal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
namespace Lanzarini.Originality05
open scoped BigOperators

def secondDiff (h : ℕ → ℤ) (r : ℕ) : ℤ := h r - 2*h (r+1) + h (r+2)

theorem signedSum_sparse_bound (n : ℕ) (g : ℕ → ℤ)
    (hg : ∀ r ∈ Finset.range (n+1), |g r| ≤ 2) :
    |signedSum n g| ≤ (2 * (n.choose (n/2) : ℤ)) *
      ((Finset.range (n+1)).filter (fun r => g r ≠ 0)).card := by
  let s := (Finset.range (n+1)).filter (fun r => g r ≠ 0)
  have he : signedSum n g = ∑ r ∈ s, (-1 : ℤ)^r * (n.choose r : ℤ) * g r := by
    unfold signedSum s
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases h : g r = 0 <;> simp [h]
  rw [he]
  calc
    _ ≤ ∑ r ∈ s, |(-1 : ℤ)^r * (n.choose r : ℤ) * g r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ s, (2 * (n.choose (n/2) : ℤ)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hm : r ∈ Finset.range (n+1) := (Finset.mem_filter.mp hr).1
      have hc : (n.choose r : ℤ) ≤ (n.choose (n/2) : ℤ) := by exact_mod_cast Nat.choose_le_middle r n
      have hb := hg r hm
      have hn : 0 ≤ (n.choose r : ℤ) := by positivity
      have hN : 0 ≤ (n.choose (n/2) : ℤ) := by positivity
      calc
        _ = (n.choose r : ℤ) * |g r| := by simp [abs_mul, abs_pow, abs_of_nonneg hn]
        _ ≤ (n.choose (n/2) : ℤ) * 2 := mul_le_mul hc hb (abs_nonneg _) hN
        _ = 2 * (n.choose (n/2) : ℤ) := by ring
    _ = _ := by simp [s, mul_comm]

theorem signed_path_weight_turn_bound (n : ℕ) (h : ℕ → ℤ)
    (hu : ∀ r : ℕ, r < n+2 → h (r+1)-h r = 1 ∨ h (r+1)-h r = -1) :
    |signedSum (n+2) h| ≤ (2 * (n.choose (n/2) : ℤ)) *
      ((Finset.range (n+1)).filter (fun r => secondDiff h r ≠ 0)).card := by
  have he : signedSum (n+2) h = signedSum n (secondDiff h) := signedSum_second_difference n h
  rw [he]
  apply signedSum_sparse_bound
  intro r hr
  have hr' := Finset.mem_range.mp hr
  have h1 := hu r (by omega)
  have h2 := hu (r+1) (by omega)
  have hh := second_difference_unit (h r) (h (r+1)) (h (r+2)) h1 h2
  change |h r - 2*h (r+1) + h (r+2)| ≤ 2
  rcases hh with hh | hh | hh <;> rw [hh] <;> norm_num

#print axioms signedSum_sparse_bound
#print axioms signed_path_weight_turn_bound
end Lanzarini.Originality05
