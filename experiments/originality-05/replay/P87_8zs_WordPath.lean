import P87_8zr_Mandatory
import P87_8zr_ColumnPhysical
namespace Lanzarini
noncomputable section
open scoped BigOperators

-- A directed step from column j to row i. Unit off-diagonal entries;
-- stationary entries use the chosen diagonal.
def p878zs_step {N : ℕ} (a : Fin N → ℝ) (s : Fin 3) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if s=0 then (if i.val=j.val+1 then 1 else 0)
    else if s=1 then (if j.val=i.val+1 then 1 else 0)
    else if i=j then (a i:ℂ) else 0

def p878zs_delta (s : Fin 3) : ℤ := if s=0 then 1 else if s=1 then -1 else 0

theorem p878zs_displacement_cons (s : Fin 3) (w : List (Fin 3)) :
    p878zr_displacement (s::w) = p878zs_delta s + p878zr_displacement w := by
  fin_cases s <;> simp [p878zr_displacement,p878zs_delta,List.count_cons] <;> omega

theorem p878zs_displacement_append (u v : List (Fin 3)) :
    p878zr_displacement (u++v) = p878zr_displacement u+p878zr_displacement v := by
  simp [p878zr_displacement,List.count_append]
  omega

theorem p878zs_step_support {N : ℕ} (a : Fin N → ℝ) (s : Fin 3) (i j : Fin N)
    (h : p878zs_step a s i j ≠ 0) : (i.val:ℤ)-(j.val:ℤ)=p878zs_delta s := by
  fin_cases s <;> simp [p878zs_step,p878zs_delta] at h ⊢
  · omega
  · omega
  · rw [h.1]; simp

theorem p878zs_step_norm {N : ℕ} (a : Fin N → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (s : Fin 3) (i j : Fin N) : ‖p878zs_step a s i j‖ ≤ 1 := by
  fin_cases s
  · by_cases h : i.val=j.val+1 <;> simp [p878zs_step,h]
  · by_cases h : j.val=i.val+1 <;> simp [p878zs_step,h]
  · by_cases h : i=j <;> simp [p878zs_step,h,Complex.norm_real,Real.norm_eq_abs,ha]

-- Ordered word product: first letter acts first on the column vector.
def p878zs_wordProd {N : ℕ} (a : Fin N → ℝ) : List (Fin 3) → Matrix (Fin N) (Fin N) ℂ
  | [] => 1
  | s::w => p878zs_wordProd a w * p878zs_step a s

theorem p878zs_word_support {N : ℕ} (a : Fin N → ℝ) (w : List (Fin 3))
    (i j : Fin N) (h : p878zs_wordProd a w i j ≠ 0) :
    (i.val:ℤ)-(j.val:ℤ)=p878zr_displacement w := by
  induction w generalizing i j with
  | nil =>
    simp [p878zs_wordProd,Matrix.one_apply] at h
    rw [h]; simp [p878zr_displacement]
  | cons s w ih =>
    rw [p878zs_wordProd,Matrix.mul_apply] at h
    have hex : ∃ k : Fin N, p878zs_wordProd a w i k * p878zs_step a s k j ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact h (Finset.sum_eq_zero fun k _ => hn k)
    obtain ⟨k,hk⟩ := hex
    have h1 := ih i k (left_ne_zero_of_mul hk)
    have h2 := p878zs_step_support a s k j (right_ne_zero_of_mul hk)
    rw [p878zs_displacement_cons]
    omega

end
end Lanzarini
