import P86_3j6_FormalCoherentSolution

namespace Lanzarini
noncomputable section

def p86_3j7_walk (q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k+1, 0 => -q 0 * p86_3j7_walk q k 1
  | k+1, j+1 => p86_3j7_walk q k j -
      q (j+1) * p86_3j7_walk q k (j+2)

theorem p86_3j7_factor (c : ℕ → ℝ) (k j : ℕ) :
    p86_3c_walk c k j =
      p86_3c_B c j * p86_3j7_walk (fun a => c a ^ 2) k j := by
  induction k generalizing j with
  | zero =>
    cases j <;> simp [p86_3c_walk, p86_3j7_walk, p86_3c_B]
  | succ k ih =>
    cases j with
    | zero =>
      simp only [p86_3c_walk, p86_3j7_walk, ih, p86_3c_B,
        Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      ring
    | succ j =>
      simp only [p86_3c_walk, p86_3j7_walk, ih, p86_3c_B,
        Finset.prod_range_succ]
      ring

theorem p86_3j7_locality (q : ℕ → ℝ) (k j : ℕ) (h : k < j) :
    p86_3j7_walk q k j = 0 := by
  induction k generalizing j with
  | zero => simp [p86_3j7_walk, show j ≠ 0 by omega]
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [p86_3j7_walk]
      rw [ih j (by omega), ih (j+2) (by omega)]
      ring

theorem p86_3j7_agreement (q d : ℕ → ℝ) (ell : ℕ)
    (h : ∀ a < ell, q a = d a) (k j : ℕ)
    (hj : j ≤ ell) (hk : k+j < 2*ell+2) :
    p86_3j7_walk q k j = p86_3j7_walk d k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    cases j with
    | zero =>
      simp only [p86_3j7_walk]
      by_cases he : ell = 0
      · have hk0 : k = 0 := by omega
        subst k
        simp [p86_3j7_walk]
      · rw [h 0 (by omega), ih 1 (by omega) (by omega)]
    | succ j =>
      simp only [p86_3j7_walk]
      rw [ih j (by omega) (by omega)]
      by_cases he : j+1 < ell
      · rw [h (j+1) he, ih (j+2) (by omega) (by omega)]
      · rw [p86_3j7_locality q k (j+2) (by omega),
          p86_3j7_locality d k (j+2) (by omega)]
        simp

theorem p86_3j7_physical_transfer (N ell : ℕ) (b : Fin N → ℝ)
    (q : ℕ → ℝ) (k : ℕ) (j : Fin N)
    (h : ∀ a < ell, p86_3c_edge N b a ^ 2 = q a)
    (hj : j.val ≤ ell) (hk : k+j.val < 2*ell+2) :
    p86_3d_jet N b k j =
      (-Complex.I)^j.val *
        ((p86_3c_B (p86_3c_edge N b) j.val *
          p86_3j7_walk q k j.val : ℝ) : ℂ) := by
  rw [p86_3d_phase_bridge, p86_3j7_factor,
    p86_3j7_agreement _ q ell h k j.val hj hk]

#print axioms p86_3j7_factor
#print axioms p86_3j7_locality
#print axioms p86_3j7_agreement
#print axioms p86_3j7_physical_transfer
end
end Lanzarini
