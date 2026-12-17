import P87_5_Weighted
open scoped BigOperators
namespace Lanzarini
noncomputable section

theorem p876_trunc_support (M : ℕ) (a b : ℕ → ℝ) (k n : ℕ)
    (h : k < n) : p871_truncated M a b k n = 0 := by
  induction k generalizing n with
  | zero => simp [p871_truncated, p871_cut, p871_power, show n ≠ 0 by omega]
  | succ k ih =>
    change p871_cut M (p871_step a b (p871_truncated M a b k)) n = 0
    simp [p871_cut, p871_step_support a b _ k ih n h]

theorem p876_reflected_locality (M : ℕ) (a b : ℕ → ℝ) (k n : ℕ)
    (h : k+n < 2*M) : p871_truncated M a b k n = p871_power a b k n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n < M
    · simp [p871_truncated, p871_cut, hn]
    · have hne : n ≠ 0 := by omega
      simp [p871_truncated, p871_cut, hn, p871_power, hne]
  | succ k ih =>
    by_cases hn : n < M
    · change p871_cut M (p871_step a b (p871_truncated M a b k)) n =
        p871_step a b (p871_power a b k) n
      simp only [p871_cut, if_pos hn, p871_step]
      rw [ih n (by omega), ih (n+1) (by omega), ih (n-1) (by omega)]
    · rw [p876_trunc_support M a b (k+1) n (by omega),
          p871_power_support a b (k+1) n (by omega)]

theorem p876_product_locality (M : ℕ) (a b : ℕ → ℝ) (p q n : ℕ)
    (h : p+q < 2*M) :
    p871_truncated M a b p n * star (p871_truncated M a b q n) =
    p871_power a b p n * star (p871_power a b q n) := by
  by_cases hp : p < n
  · rw [p876_trunc_support M a b p n hp, p871_power_support a b p n hp]
    simp
  by_cases hq : q < n
  · rw [p876_trunc_support M a b q n hq, p871_power_support a b q n hq]
    simp
  rw [p876_reflected_locality M a b p n (by omega),
      p876_reflected_locality M a b q n (by omega)]

def p876_coeff (v : ℕ → ℕ → ℂ) (j d : ℕ) : ℂ :=
  ∑ p ∈ Finset.range (d+1), ((-Complex.I)^p * Complex.I^(d-p) /
    ((p.factorial:ℂ)*((d-p).factorial:ℂ))) *
      ∑ n ∈ Finset.range (d+1), (n:ℂ)^j * (v p n * star (v (d-p) n))

theorem p876_coeff_locality (M : ℕ) (a b : ℕ → ℝ) (j d : ℕ)
    (h : d < 2*M) :
    p876_coeff (p871_truncated M a b) j d = p876_coeff (p871_power a b) j d := by
  unfold p876_coeff
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [p876_product_locality M a b p (d-p) n (by omega)]

#print axioms p876_trunc_support
#print axioms p876_reflected_locality
#print axioms p876_product_locality
#print axioms p876_coeff_locality
end
end Lanzarini
