import P86_3j9_AmplitudeNormalizationBridge

namespace Lanzarini
noncomputable section

def p86_3j10_linearSolution (g : ℕ → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => c
  | n+1 => (∑ i : Fin (n+1), g (n-i.val) * p86_3j10_linearSolution g c i.val) / ((n:ℝ)+1)
termination_by n => n
decreasing_by exact i.isLt

theorem p86_3j10_linear_step (g : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*p86_3j10_linearSolution g c (n+1) =
      ∑ i ∈ Finset.range (n+1), g (n-i)*p86_3j10_linearSolution g c i := by
  rw [p86_3j10_linearSolution]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hn]
  exact Fin.sum_univ_eq_sum_range
    (fun i : ℕ => g (n-i)*p86_3j10_linearSolution g c i) (n+1)

theorem p86_3j10_linear_unique (g Y Z : ℕ → ℝ)
    (h0 : Y 0 = Z 0)
    (hy : ∀ n : ℕ, ((n:ℝ)+1)*Y (n+1) =
      ∑ i ∈ Finset.range (n+1), g (n-i)*Y i)
    (hz : ∀ n : ℕ, ((n:ℝ)+1)*Z (n+1) =
      ∑ i ∈ Finset.range (n+1), g (n-i)*Z i) :
    ∀ n, Y n = Z n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ k =>
      have hs : (∑ i ∈ Finset.range (k+1), g (k-i)*Y i) =
          ∑ i ∈ Finset.range (k+1), g (k-i)*Z i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ih i (Finset.mem_range.mp hi)]
      have hn : (k:ℝ)+1 ≠ 0 := by positivity
      apply mul_left_cancel₀ hn
      exact (hy k).trans (hs.trans (hz k).symm)

theorem p86_3j10_linear_exists (g : ℕ → ℝ) (c : ℝ) :
    ∃ Y : ℕ → ℝ, Y 0 = c ∧
      ∀ n : ℕ, ((n:ℝ)+1)*Y (n+1) =
        ∑ i ∈ Finset.range (n+1), g (n-i)*Y i := by
  exact ⟨p86_3j10_linearSolution g c, by rw [p86_3j10_linearSolution],
    p86_3j10_linear_step g c⟩

#print axioms p86_3j10_linear_step
#print axioms p86_3j10_linear_unique
#print axioms p86_3j10_linear_exists
end
end Lanzarini
