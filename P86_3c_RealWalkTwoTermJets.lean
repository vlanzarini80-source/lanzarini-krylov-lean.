import P86_3b_PhysicalWedgeJets

namespace Lanzarini

-- Zero extension includes both boundaries, without a fictitious terminal edge.
def p86_3c_edge (N : ℕ) (b : Fin N → ℝ) (j : ℕ) : ℝ :=
  if h : j+1 < N then b ⟨j, by omega⟩ else 0

def p86_3c_walk (c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k+1, 0 => -c 0 * p86_3c_walk c k 1
  | k+1, j+1 => c j * p86_3c_walk c k j -
      c (j+1) * p86_3c_walk c k (j+2)

def p86_3c_B (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∏ l ∈ Finset.range j, c l

def p86_3c_S (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range j, c l ^ 2

theorem p86_3c_terminal (N : ℕ) (b : Fin N → ℝ) (j : ℕ)
    (h : N ≤ j+1) : p86_3c_edge N b j = 0 := by
  simp [p86_3c_edge, show ¬ j+1 < N by omega]

theorem p86_3c_walk_locality (c : ℕ → ℝ) (k j : ℕ) (h : k < j) :
    p86_3c_walk c k j = 0 := by
  induction k generalizing j with
  | zero => simp [p86_3c_walk, show j ≠ 0 by omega]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [p86_3c_walk]
      rw [ih j (by omega), ih (j+2) (by omega)]
      ring

theorem p86_3c_walk_parity (c : ℕ → ℝ) (k j : ℕ)
    (h : k % 2 ≠ j % 2) : p86_3c_walk c k j = 0 := by
  induction k generalizing j with
  | zero =>
    simp [p86_3c_walk, show j ≠ 0 by omega]
  | succ k ih =>
    cases j with
    | zero =>
      simp only [p86_3c_walk]
      rw [ih 1 (by omega), mul_zero]
    | succ j =>
      simp only [p86_3c_walk]
      rw [ih j (by omega), ih (j+2) (by omega)]
      ring

theorem p86_3c_walk_first (c : ℕ → ℝ) (j : ℕ) :
    p86_3c_walk c j j = p86_3c_B c j := by
  induction j with
  | zero => simp [p86_3c_walk, p86_3c_B]
  | succ j ih =>
    simp only [p86_3c_walk, p86_3c_B, Finset.prod_range_succ]
    rw [ih, p86_3c_walk_locality c j (j+2) (by omega)]
    unfold p86_3c_B
    ring

theorem p86_3c_walk_second (c : ℕ → ℝ) (j : ℕ) :
    p86_3c_walk c (j+2) j = -p86_3c_B c j * p86_3c_S c (j+1) := by
  induction j with
  | zero =>
    simp [p86_3c_walk, p86_3c_B, p86_3c_S, Finset.sum_range_succ]
    ring
  | succ j ih =>
    change c j * p86_3c_walk c (j+2) j -
      c (j+1) * p86_3c_walk c (j+2) (j+2) = _
    rw [ih, p86_3c_walk_first]
    simp only [p86_3c_B, p86_3c_S, Finset.prod_range_succ, Finset.sum_range_succ]
    ring

theorem p86_3c_walk_next_zero (c : ℕ → ℝ) (j : ℕ) :
    p86_3c_walk c (j+1) j = 0 :=
  p86_3c_walk_parity c (j+1) j (by omega)

theorem p86_3c_walk_third_zero (c : ℕ → ℝ) (j : ℕ) :
    p86_3c_walk c (j+3) j = 0 :=
  p86_3c_walk_parity c (j+3) j (by omega)

#print axioms p86_3c_terminal
#print axioms p86_3c_walk_locality
#print axioms p86_3c_walk_parity
#print axioms p86_3c_walk_first
#print axioms p86_3c_walk_second
#print axioms p86_3c_walk_next_zero
#print axioms p86_3c_walk_third_zero

end Lanzarini
