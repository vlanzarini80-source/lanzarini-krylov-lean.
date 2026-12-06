import P86_3j7_FormalPhysicalTransfer

namespace Lanzarini
noncomputable section

-- Coefficients of the reciprocal mass, constructed recursively.
def p86_3j8_inverse (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => -∑ i : Fin (n+1), w (n+1-i.val) * p86_3j8_inverse w i.val
termination_by n => n
decreasing_by exact i.isLt

theorem p86_3j8_normalization (w : ℕ → ℝ) (hw : w 0 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), w (n-i)*p86_3j8_inverse w i) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [p86_3j8_inverse, hw]
  | succ n =>
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, hw, one_mul, Nat.succ_ne_zero, if_false]
    rw [p86_3j8_inverse]
    have hs :
        (∑ i : Fin (n+1), w (n+1-i.val) * p86_3j8_inverse w i.val) =
        ∑ i ∈ Finset.range (n+1), w (n+1-i) * p86_3j8_inverse w i :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => w (n+1-i) * p86_3j8_inverse w i) (n+1)
    rw [hs]
    ring

theorem p86_3j8_inverse_unique (w H : ℕ → ℝ) (hw : w 0 = 1)
    (h : ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), w (n-i)*H i) =
      if n = 0 then 1 else 0) :
    ∀ n, H n = p86_3j8_inverse w n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := h n
    have hc := p86_3j8_normalization w hw n
    rw [Finset.sum_range_succ] at he hc
    simp only [Nat.sub_self, hw, one_mul] at he hc
    have hs : (∑ i ∈ Finset.range n, w (n-i)*H i) =
        ∑ i ∈ Finset.range n, w (n-i)*p86_3j8_inverse w i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi)]
    rw [hs] at he
    linarith

theorem p86_3j8_coherent_mass_normalization (A B : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), p86_3j5_weight A B (n-i) *
      p86_3j8_inverse (p86_3j5_weight A B) i) =
      if n = 0 then 1 else 0 :=
  p86_3j8_normalization _ rfl n

-- The unnormalized moment identity holds at each coefficient, without truncation.
theorem p86_3j8_moment_coefficient (A B : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*p86_3j5_weight A B (n+1) -
      A*(n:ℝ)*p86_3j5_weight A B n =
      (A+B)*p86_3j5_weight A B n := by
  linear_combination p86_3j5_weight_step A B n

#print axioms p86_3j8_normalization
#print axioms p86_3j8_inverse_unique
#print axioms p86_3j8_coherent_mass_normalization
#print axioms p86_3j8_moment_coefficient
end
end Lanzarini
