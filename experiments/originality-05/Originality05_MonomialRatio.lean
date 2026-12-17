import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Lanzarini.Originality05
open scoped BigOperators

-- The degree-k residual monomial divided by the k positive pivot factors.
-- This is a scalar algebraic bound, not an identification of the physical Jacobian.
theorem residual_product_ratio (k : ℕ) (A β : ℝ) (hβ : 0 < β)
    (a b : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ A^2)
    (hb : ∀ i, β^2 ≤ b i) :
    (∏ i, a i)/(∏ i, b i) ≤ (A/β)^(2*k) := by
  have hn : (∏ i, a i) ≤ (A^2)^k := by
    calc
      _ ≤ ∏ _i : Fin k, A^2 := Finset.prod_le_prod (fun i _ => (ha i).1) (fun i _ => (ha i).2)
      _ = _ := by simp
  have hd : (β^2)^k ≤ ∏ i, b i := by
    calc
      _ = ∏ _i : Fin k, β^2 := by simp
      _ ≤ _ := Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => hb i)
  have hdpos : 0 < (β^2)^k := by positivity
  have hnon : 0 ≤ ∏ i, a i := Finset.prod_nonneg (fun i _ => (ha i).1)
  calc
    _ ≤ (∏ i, a i)/(β^2)^k := div_le_div_of_nonneg_left hnon hdpos hd
    _ ≤ (A^2)^k/(β^2)^k := div_le_div_of_nonneg_right hn (le_of_lt hdpos)
    _ = _ := by rw [← div_pow, ← div_pow, ← pow_mul]

#print axioms residual_product_ratio
end Lanzarini.Originality05
