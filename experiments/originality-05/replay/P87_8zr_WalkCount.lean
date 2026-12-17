import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Lanzarini

-- A list enumeration with repetitions is intentional: it counts every
-- choice of positions for a prescribed mandatory subsequence.
def p878zr_steps : List (Fin 3) := [0,1,2]

def p878zr_superwords : ℕ → List (Fin 3) → List (List (Fin 3))
  | 0, [] => [[]]
  | 0, _::_ => []
  | n+1, [] => p878zr_steps.flatMap (fun x => (p878zr_superwords n []).map (x::·))
  | n+1, a::w =>
    (p878zr_superwords n w).map (a::·) ++
      p878zr_steps.flatMap (fun x => (p878zr_superwords n (a::w)).map (x::·))

theorem p878zr_steps_mem (x : Fin 3) : x ∈ p878zr_steps := by
  fin_cases x <;> simp [p878zr_steps]

-- Any word containing the mandatory subsequence occurs in the enumeration.
theorem p878zr_superword_complete {w v : List (Fin 3)} (h : w.Sublist v) :
    v ∈ p878zr_superwords v.length w := by
  induction h with
  | slnil => simp [p878zr_superwords]
  | @cons w v x h ih =>
    cases w with
    | nil =>
      simp only [List.length_cons,p878zr_superwords,List.mem_flatMap]
      exact ⟨x,p878zr_steps_mem x,List.mem_map.mpr ⟨v,ih,rfl⟩⟩
    | cons a w =>
      simp only [List.length_cons,p878zr_superwords,List.mem_append,List.mem_flatMap]
      exact Or.inr ⟨x,p878zr_steps_mem x,List.mem_map.mpr ⟨v,ih,rfl⟩⟩
  | @cons₂ w v x h ih =>
    simp only [List.length_cons,p878zr_superwords,List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨v,ih,rfl⟩)

theorem p878zr_superword_length (n : ℕ) (w : List (Fin 3)) :
    (p878zr_superwords n w).length = n.choose w.length * 3^(n-w.length) := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [p878zr_superwords]
  | succ n ih =>
    cases w with
    | nil =>
      simp [p878zr_superwords,p878zr_steps,ih,pow_succ]
      omega
    | cons a w =>
      simp only [p878zr_superwords,p878zr_steps,List.length_append,List.length_map,List.flatMap_cons,List.flatMap_nil,List.length_nil,add_zero,List.length_cons,ih]
      rw [Nat.choose_succ_succ]
      by_cases h : w.length < n
      · rw [show n+1-(w.length+1)=n-w.length by omega,
          show n-w.length=n-(w.length+1)+1 by omega, pow_succ]
        ring
      · by_cases he : w.length=n
        · subst n
          simp
        · have hh : n < w.length := by omega
          simp [Nat.choose_eq_zero_of_lt hh, Nat.choose_eq_zero_of_lt (show n < w.length+1 by omega)]

#print axioms p878zr_superword_complete
#print axioms p878zr_superword_length
end Lanzarini
