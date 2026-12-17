import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega
namespace Lanzarini.Originality05

-- A local turn is exactly the event where the two unit increments differ.
theorem second_difference_straight (a b c : ℤ)
    (hs : b-a = c-b) : a - 2*b + c = 0 := by omega

theorem second_difference_turn (a b c : ℤ)
    (h₁ : b-a = 1 ∨ b-a = -1)
    (h₂ : c-b = 1 ∨ c-b = -1)
    (ht : b-a ≠ c-b) :
    a - 2*b + c = 2 ∨ a - 2*b + c = -2 := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega

theorem second_difference_unit (a b c : ℤ)
    (h₁ : b-a = 1 ∨ b-a = -1)
    (h₂ : c-b = 1 ∨ c-b = -1) :
    a - 2*b + c = 0 ∨ a - 2*b + c = 2 ∨ a - 2*b + c = -2 := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega

#print axioms second_difference_straight
#print axioms second_difference_turn
#print axioms second_difference_unit
end Lanzarini.Originality05
