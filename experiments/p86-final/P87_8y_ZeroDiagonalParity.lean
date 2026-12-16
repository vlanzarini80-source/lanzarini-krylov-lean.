import P87_8y_MatrixWalkExpansion
open scoped BigOperators
namespace Lanzarini
noncomputable section

-- In a nearest-neighbour walk without stays, each step changes the parity.
theorem p878y_walk_no_stay_parity (w : ℕ → ℕ) (k : ℕ)
    (h : p878y_walkSteps w k) (hstays : ∀ i < k, w (i+1) ≠ w i) :
    w k % 2 = (w 0 + k) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (fun i hi => h i (by omega)) (fun i hi => hstays i (by omega))
    have hh := h k (by omega)
    have hne := hstays k (by omega)
    omega

theorem p878y_zero_diagonal_monomial_parity {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hdiag : ∀ i, A i i = 0)
    (w : ℕ → Fin N) (k : ℕ) (hne : p878y_walkMonomial A w k ≠ 0) :
    (w k).val % 2 = ((w 0).val + k) % 2 := by
  apply p878y_walk_no_stay_parity _ k (p878y_nonzero_monomial_steps A hband w k hne)
  intro i hi he
  have he' : w (i+1) = w i := Fin.ext he
  apply hne
  unfold p878y_walkMonomial
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
  rw [he',hdiag]

-- Exact parity obstruction for entries of every power, not a sampled coefficient.
theorem p878y_zero_diagonal_power_parity {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hdiag : ∀ i, A i i = 0)
    (z j : Fin N) (k : ℕ) (hp : j.val % 2 ≠ (z.val+k)%2) :
    (A^k) j z = 0 := by
  rw [p878y_matrix_power_walk_expansion]
  apply Finset.sum_eq_zero
  intro w _
  rw [p878y_pathTerm_monomial]
  split
  next hstart =>
    by_contra hne
    have h := p878y_zero_diagonal_monomial_parity A hband hdiag _ k hne
    have hend : p878y_pathVertices j w k = j := by simp [p878y_pathVertices]
    rw [hstart,hend] at h
    exact hp h
  next => rfl

-- All coefficients of a product retain the combined parity of its factors.
theorem p878y_parity_convolution {R : Type*} [Semiring R]
    (x y : ℕ → R) (p q k : ℕ)
    (hx : ∀ n, n%2 ≠ p%2 → x n = 0)
    (hy : ∀ n, n%2 ≠ q%2 → y n = 0)
    (w : ℕ → R) (hk : k%2 ≠ (p+q)%2) :
    (∑ i ∈ Finset.range (k+1), w i * x i * y (k-i)) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
  by_cases hxi : i%2 = p%2
  · have hyi : (k-i)%2 ≠ q%2 := by omega
    rw [hy _ hyi,mul_zero]
  · rw [hx _ hxi,mul_zero,zero_mul]

#print axioms p878y_walk_no_stay_parity
#print axioms p878y_zero_diagonal_monomial_parity
#print axioms p878y_zero_diagonal_power_parity
#print axioms p878y_parity_convolution
end
end Lanzarini
