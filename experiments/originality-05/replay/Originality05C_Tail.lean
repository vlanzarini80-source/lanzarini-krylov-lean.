import Mathlib
namespace Lanzarini.Originality05C
open Finset
noncomputable def headBound (B : ℕ → ℝ) (Y : ℝ) : ℕ → ℝ
  | 0 => 2 * Y
  | n+1 => (1+B n)*headBound B Y n

theorem headBound_lower (B : ℕ → ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hB : ∀ n, 0 ≤ B n) (n : ℕ) : 2*Y ≤ headBound B Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [headBound]
    have hn : 0 ≤ headBound B Y n := by linarith
    nlinarith [mul_nonneg (hB n) hn]

theorem headBound_monotone (B : ℕ → ℝ) (Y : ℝ) (hY : 0 ≤ Y)
    (hB : ∀ n, 0 ≤ B n) : Monotone (headBound B Y) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [headBound]
  have hn : 0 ≤ headBound B Y n := by linarith [headBound_lower B Y hY hB n]
  nlinarith [mul_nonneg (hB n) hn]

theorem triangular_uniform (B : ℕ → ℝ) (Y : ℝ) (N : ℕ)
    (hY : 0 ≤ Y) (hB : ∀ n, 0 ≤ B n)
    (hTail : ∀ p ≥ N, B p ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ) (x y : ℕ → ℝ) (L : ℕ → ℕ → ℝ),
      0 ≤ D →
      (∀ p, |y p| ≤ Y*D) →
      (∀ p, ∑ j ∈ range p, |L p j| ≤ B p) →
      (∀ p, x p + ∑ j ∈ range p, L p j*x j = y p) →
      ∀ p, |x p| ≤ C*D := by
  let H := headBound B Y
  have hlo : ∀ n, 2*Y ≤ H n := headBound_lower B Y hY hB
  have hm : Monotone H := headBound_monotone B Y hY hB
  have hn : ∀ n, 0 ≤ H n := fun n => by linarith [hlo n]
  refine ⟨H N, hn N, ?_⟩
  intro D x y L hD hy hrow heq p
  have hstep (p : ℕ) (T : ℝ) (hT : 0 ≤ T)
      (hp : ∀ j < p, |x j| ≤ T) : |x p| ≤ Y*D + B p*T := by
    have hex : x p = y p - ∑ j ∈ range p, L p j*x j := by linarith [heq p]
    rw [hex]
    calc
      |y p - ∑ j ∈ range p, L p j*x j| ≤ |y p| + |∑ j ∈ range p, L p j*x j| := abs_sub _ _
      _ ≤ Y*D + ∑ j ∈ range p, |L p j*x j| :=
        add_le_add (hy p) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ Y*D + ∑ j ∈ range p, |L p j| * T := by
        gcongr with j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hp j (mem_range.mp hj)) (abs_nonneg _)
      _ ≤ Y*D + B p*T := by
        rw [← Finset.sum_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (hrow p) hT) _
  have hhead : ∀ n, |x n| ≤ H (n+1)*D := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hs := hstep n (H n*D) (mul_nonneg (hn n) hD) fun j hj =>
        (ih j hj).trans (mul_le_mul_of_nonneg_right (hm (by omega)) hD)
      have hh : H (n+1) = (1+B n)*H n := rfl
      rw [hh]
      have hYH : Y ≤ H n := by linarith [hlo n]
      nlinarith [mul_le_mul_of_nonneg_right hYH hD]
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : p < N
    · exact (hhead p).trans (mul_le_mul_of_nonneg_right (hm (by omega)) hD)
    · have h := hstep p (H N*D) (mul_nonneg (hn N) hD) (fun j hj => ih j hj)
      have h1 := mul_le_mul_of_nonneg_right (hTail p (by omega)) (mul_nonneg (hn N) hD)
      have h2 := mul_le_mul_of_nonneg_right (hlo N) hD
      nlinarith

#print axioms headBound_lower
#print axioms headBound_monotone
#print axioms triangular_uniform
end Lanzarini.Originality05C
