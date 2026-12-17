import Originality05C_Physical
namespace Lanzarini
noncomputable section
open Finset

def originality05C_join {N : ℕ} (u v : ℕ → Fin N) (k l r : ℕ) : Fin N :=
  if r ≤ k then u r else v (k+l-r)

theorem originality05C_join_left {N : ℕ} (u v : ℕ → Fin N) (k l r : ℕ)
    (hr : r ≤ k) :
    originality05C_join u v k l r = u r := by simp [originality05C_join,hr]

theorem originality05C_join_right {N : ℕ} (u v : ℕ → Fin N) (k l r : ℕ)
    (hend : u k = v l) (hr : r ≤ l) :
    originality05C_join u v k l (k+r) = v (l-r) := by
  by_cases h : r=0
  · subst r
    simp [originality05C_join,hend]
  · have hh : ¬ k+r ≤ k := by omega
    rw [originality05C_join, if_neg hh]
    congr 1
    omega

theorem originality05C_join_monomial {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, star (A i j) = A j i)
    (u v : ℕ → Fin N) (k l : ℕ) (hend : u k = v l) :
    p878y_walkMonomial A (originality05C_join u v k l) (k+l) =
      p878y_walkMonomial A u k * star (p878y_walkMonomial A v l) := by
  unfold p878y_walkMonomial
  rw [prod_range_add]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    rw [originality05C_join_left _ _ _ _ _ (by omega),
        originality05C_join_left _ _ _ _ _ (by omega)]
  · rw [star_prod, ← prod_range_reflect]
    apply prod_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    rw [show k+(l-1-i)+1=k+(l-1-i+1) by omega,
      originality05C_join_right _ _ _ _ _ hend (by omega),
      originality05C_join_right _ _ _ _ _ hend (by omega),
      hA]
    congr 2 <;> omega

#print axioms originality05C_join_left
#print axioms originality05C_join_right
#print axioms originality05C_join_monomial
end
end Lanzarini
