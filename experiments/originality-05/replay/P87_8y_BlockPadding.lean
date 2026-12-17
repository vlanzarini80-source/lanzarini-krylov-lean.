import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open scoped BigOperators
namespace Lanzarini
noncomputable section

-- The two blocks are dynamically decoupled at every order (including k=0).
theorem p878y_block_power {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m m ℂ) (k : ℕ) :
    (Matrix.fromBlocks A (0 : Matrix n m ℂ) (0 : Matrix m n ℂ) B)^k =
      Matrix.fromBlocks (A^k) (0 : Matrix n m ℂ) (0 : Matrix m n ℂ) (B^k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

theorem p878y_block_power_inside {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m m ℂ) (k : ℕ)
    (i j : n) :
    ((Matrix.fromBlocks A (0 : Matrix n m ℂ) (0 : Matrix m n ℂ) B)^k)
      (Sum.inl i) (Sum.inl j) = (A^k) i j := by
  rw [p878y_block_power]; rfl

theorem p878y_block_power_outside {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m m ℂ) (k : ℕ)
    (i : m) (j : n) :
    ((Matrix.fromBlocks A (0 : Matrix n m ℂ) (0 : Matrix m n ℂ) B)^k)
      (Sum.inr i) (Sum.inl j) = 0 := by
  rw [p878y_block_power]; rfl

-- All coefficients of the padded exponential entry are compared, not just finitely many.
theorem p878y_block_series_inside {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m m ℂ)
    (i j : n) (c : ℕ → ℂ) :
    (∑' k, c k * ((Matrix.fromBlocks A (0 : Matrix n m ℂ) (0 : Matrix m n ℂ) B)^k)
        (Sum.inl i) (Sum.inl j)) = ∑' k, c k * (A^k) i j := by
  congr 1
  funext k
  rw [p878y_block_power_inside]

theorem p878y_block_series_outside {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m m ℂ)
    (i : m) (j : n) (c : ℕ → ℂ) :
    (∑' k, c k * ((Matrix.fromBlocks A (0 : Matrix n m ℂ) (0 : Matrix m n ℂ) B)^k)
        (Sum.inr i) (Sum.inl j)) = 0 := by
  simp only [p878y_block_power_outside, mul_zero, tsum_zero]

-- Padding a state by zero preserves all weighted finite quadratic moments.
theorem p878y_block_weighted_moment {n m : Type*} [Fintype n] [Fintype m]
    (x : n → ℂ) (w : n ⊕ m → ℝ) :
    (∑ i : n ⊕ m, w i * ‖(Sum.elim x (fun _ : m => (0 : ℂ))) i‖^2) =
      ∑ i : n, w (Sum.inl i) * ‖x i‖^2 := by
  rw [Fintype.sum_sum_type]
  simp

#print axioms p878y_block_power
#print axioms p878y_block_power_inside
#print axioms p878y_block_power_outside
#print axioms p878y_block_series_inside
#print axioms p878y_block_series_outside
#print axioms p878y_block_weighted_moment
end
end Lanzarini
