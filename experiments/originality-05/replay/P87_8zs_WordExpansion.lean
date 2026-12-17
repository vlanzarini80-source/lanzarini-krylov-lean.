import P87_8zs_WordMark
import Mathlib.Data.Finset.Prod
namespace Lanzarini
noncomputable section
open scoped BigOperators

def p878zs_words : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | n+1 => ((Finset.univ : Finset (Fin 3)) ×ˢ p878zs_words n).image (fun p : Fin 3 × List (Fin 3) => p.1::p.2)

theorem p878zs_words_length (n : ℕ) (w : List (Fin 3)) (hw : w ∈ p878zs_words n) :
    w.length=n := by
  induction n generalizing w with
  | zero => simpa [p878zs_words] using hw
  | succ n ih =>
    obtain ⟨⟨s,v⟩,hp,rfl⟩ := Finset.mem_image.mp hw
    simp [ih v (Finset.mem_product.mp hp).2]

theorem p878zs_words_complete (w : List (Fin 3)) : w ∈ p878zs_words w.length := by
  induction w with
  | nil => simp [p878zs_words]
  | cons s w ih =>
    exact Finset.mem_image.mpr ⟨(s,w),Finset.mem_product.mpr ⟨Finset.mem_univ _,ih⟩,rfl⟩

theorem p878zs_step_sum {N : ℕ} (a : Fin N → ℝ) :
    ∑ s : Fin 3, p878zs_step a s = p878zr_jacobi a (fun _ => 1) := by
  ext i j
  rw [Matrix.sum_apply,Fin.sum_univ_three]
  by_cases he : i=j
  · subst i
    simp [p878zs_step,p878zr_jacobi]
  · by_cases h1 : i.val=j.val+1
    · have h2 : ¬ j.val=i.val+1 := by omega
      simp [p878zs_step,p878zr_jacobi,he,h1,h2,eq_comm] <;> omega
    · by_cases h2 : j.val=i.val+1
      · simp [p878zs_step,p878zr_jacobi,he,h1,h2,eq_comm] <;> omega
      · simp [p878zs_step,p878zr_jacobi,he,h1,h2,eq_comm] <;> omega

-- The full finite matrix power is the sum of its directed-word products.
theorem p878zs_power_words {N : ℕ} (a : Fin N → ℝ) (n : ℕ) :
    (p878zr_jacobi a (fun _ => 1))^n = ∑ w ∈ p878zs_words n, p878zs_wordProd a w := by
  induction n with
  | zero => simp [p878zs_words,p878zs_wordProd]
  | succ n ih =>
    rw [pow_succ,ih,←p878zs_step_sum]
    simp only [p878zs_words]
    rw [Finset.sum_image]
    · rw [Finset.sum_product,Finset.sum_mul]
      simp only [p878zs_wordProd,Finset.mul_sum]
      exact Finset.sum_comm
    · intro x hx y hy he
      cases x
      cases y
      simp_all

end
end Lanzarini
