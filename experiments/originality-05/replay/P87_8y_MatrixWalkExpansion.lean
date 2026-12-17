import P87_8y_WalkMonomials
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
namespace Lanzarini
noncomputable section

-- A function specifying the k vertices before each step, with final vertex j.
def p878y_pathVertices {N k : ℕ} (j : Fin N) (w : Fin k → Fin N) (i : ℕ) : Fin N :=
  if h : i < k then w ⟨i,h⟩ else j

-- Recursive expansion term, with the initial Kronecker delta, not an assumed coefficient.
def p878y_pathTerm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : Fin N) :
    (k : ℕ) → Fin N → (Fin k → Fin N) → ℂ
  | 0, j, _ => if j = z then 1 else 0
  | k+1, j, w =>
      A j (w (Fin.last k)) *
        p878y_pathTerm A z k (w (Fin.last k)) (fun i => w i.castSucc)

theorem p878y_pathTerm_snoc {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (z j l : Fin N) (w : Fin k → Fin N) :
    p878y_pathTerm A z (k+1) j (Fin.snoc w l) =
      A j l * p878y_pathTerm A z k l w := by
  simp only [p878y_pathTerm,Fin.snoc_last,Fin.snoc_castSucc]

theorem p878y_matrix_power_walk_expansion {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (z j : Fin N) (k : ℕ) :
    (A^k) j z = ∑ w : Fin k → Fin N, p878y_pathTerm A z k j w := by
  induction k generalizing j with
  | zero =>
    simp [p878y_pathTerm,Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply]
    simp_rw [ih]
    simp_rw [Finset.mul_sum]
    calc
      (∑ x : Fin N, ∑ i : Fin k → Fin N, A j x * p878y_pathTerm A z k x i) =
          ∑ p : Fin N × (Fin k → Fin N), A j p.1 * p878y_pathTerm A z k p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin N × (Fin k → Fin N) =>
          A j p.1 * p878y_pathTerm A z k p.1 p.2)).symm
      _ = ∑ w : Fin (k+1) → Fin N, p878y_pathTerm A z (k+1) j w := by
        apply Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k+1) => Fin N))
        intro p
        exact (p878y_pathTerm_snoc A z j p.1 p.2).symm

theorem p878y_pathVertices_prefix {N k : ℕ} (j l : Fin N) (w : Fin k → Fin N)
    (i : ℕ) (hi : i ≤ k) :
    p878y_pathVertices j (Fin.snoc w l) i = p878y_pathVertices l w i := by
  unfold p878y_pathVertices
  have h : i < k+1 := by omega
  rw [dif_pos h]
  by_cases hk : i < k
  · rw [dif_pos hk]
    exact Fin.snoc_castSucc (α := fun _ : Fin (k+1) => Fin N) l w ⟨i,hk⟩
  · rw [dif_neg hk]
    have he : (⟨i,h⟩ : Fin (k+1)) = Fin.last k := Fin.ext (by change i = k; omega)
    rw [he,Fin.snoc_last]

theorem p878y_pathTerm_monomial {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (z j : Fin N) (k : ℕ) (w : Fin k → Fin N) :
    p878y_pathTerm A z k j w =
      if p878y_pathVertices j w 0 = z then
        p878y_walkMonomial A (p878y_pathVertices j w) k else 0 := by
  induction k generalizing j with
  | zero => simp [p878y_pathTerm,p878y_pathVertices,p878y_walkMonomial]
  | succ k ih =>
    obtain ⟨⟨l,u⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (k+1) => Fin N)).surjective w
    change p878y_pathTerm A z (k+1) j (Fin.snoc u l) =
      if p878y_pathVertices j (Fin.snoc u l) 0 = z then
        p878y_walkMonomial A (p878y_pathVertices j (Fin.snoc u l)) (k+1) else 0
    rw [p878y_pathTerm_snoc, ih,
        p878y_pathVertices_prefix j l u 0 (Nat.zero_le k)]
    unfold p878y_walkMonomial
    rw [Finset.prod_range_succ]
    have hprod :
        (∏ i ∈ Finset.range k, A (p878y_pathVertices j (Fin.snoc u l) (i+1))
          (p878y_pathVertices j (Fin.snoc u l) i)) =
        ∏ i ∈ Finset.range k, A (p878y_pathVertices l u (i+1))
          (p878y_pathVertices l u i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [p878y_pathVertices_prefix j l u (i+1) (by omega),
          p878y_pathVertices_prefix j l u i (by omega)]
    rw [hprod,p878y_pathVertices_prefix j l u k le_rfl]
    have hj : p878y_pathVertices j (Fin.snoc u l) (k+1) = j := by simp [p878y_pathVertices]
    have hl : p878y_pathVertices l u k = l := by simp [p878y_pathVertices]
    rw [hj,hl]
    split <;> simp [mul_comm]

-- A specified factor at site n cannot appear in a nonzero summand below its distance threshold.
theorem p878y_matrix_power_term_distance {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z j : Fin N) (hz : z.val = 0) (k i n : ℕ) (w : Fin k → Fin N)
    (hne : p878y_pathTerm A z k j w ≠ 0) (hi : i < k)
    (hn : (p878y_pathVertices j w i).val = n)
    (hn' : (p878y_pathVertices j w (i+1)).val = n) :
    n+1+(n-j.val)+(j.val-n) ≤ k := by
  rw [p878y_pathTerm_monomial] at hne
  split at hne
  next hstart =>
    exact p878y_jacobi_monomial_distance A hband _ k i n j.val hne
      (by rw [hstart,hz]) (by simp [p878y_pathVertices]) hi hn hn'
  next => exact (hne rfl).elim

-- In the coefficient H^(m+1) at site m, any nonzero walk summand
-- has at most one diagonal factor at m.
theorem p878y_matrix_power_term_no_second {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z j : Fin N) (hz : z.val = 0) (m : ℕ) (hj : j.val = m)
    (w : Fin (m+1) → Fin N) (hne : p878y_pathTerm A z (m+1) j w ≠ 0) :
    ((Finset.range (m+1)).filter (fun i =>
      (p878y_pathVertices j w i).val = m ∧
      (p878y_pathVertices j w (i+1)).val = m)).card ≤ 1 := by
  rw [p878y_pathTerm_monomial] at hne
  split at hne
  next hstart =>
    exact p878y_jacobi_monomial_no_second A hband _ m hne
      (by rw [hstart,hz]) (by simp [p878y_pathVertices,hj])
  next => exact (hne rfl).elim

#print axioms p878y_pathTerm_snoc
#print axioms p878y_matrix_power_walk_expansion
#print axioms p878y_pathVertices_prefix
#print axioms p878y_pathTerm_monomial
#print axioms p878y_matrix_power_term_distance
#print axioms p878y_matrix_power_term_no_second
end
end Lanzarini
