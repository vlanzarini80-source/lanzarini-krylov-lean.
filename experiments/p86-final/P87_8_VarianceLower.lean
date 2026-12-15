import P87_8_CoefficientTransfer
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

def p878_tailConstant (a b : ℕ → ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  (∑' k : ℕ, ‖p876_coeff (p871_power a b) j (k+3) * (R:ℂ)^(k+3)‖) / R^3

theorem p878_tailConstant_nonneg (a b : ℕ → ℝ) (R : ℝ) (hR : 0 < R) (j : ℕ) :
    0 ≤ p878_tailConstant a b R j := by
  unfold p878_tailConstant
  exact div_nonneg (tsum_nonneg (fun _ => norm_nonneg _)) (by positivity)

theorem p878_moment_quadratic_remainder (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : |t| ≤ R) (j : ℕ) (hj : 0 < j) :
    |p877_moment a b j t - (b 1)^2*t^2| ≤ p878_tailConstant a b R j*|t|^3 := by
  have h := p877_physical_remainder a b C R hC hR hCR ha hb t ht j 3
  have hp : (∑ k ∈ Finset.range 3, p876_coeff (p871_power a b) j k * (t:ℂ)^k) =
      (b 1 : ℂ)^2*(t:ℂ)^2 := by
    simp [Finset.sum_range_succ, p878_coeff_zero a b j hj,
      p878_coeff_one a b j hj, p878_coeff_two a b j hj]
  rw [hp] at h
  change ‖(p877_moment a b j t : ℂ) - (b 1 : ℂ)^2*(t:ℂ)^2‖ ≤ _ at h
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  unfold p878_tailConstant
  rw [div_pow] at h
  exact h.trans_eq (by ring)

-- A cubic remainder is sufficient for positivity; no parity assumption is needed.
theorem p878_variance_from_moment_remainders (x y c E F t : ℝ)
    (hc : 0 < c) (hE : 0 ≤ E) (hF : 0 ≤ F) (ht : |t| ≤ 1)
    (hx : |x-c*t^2| ≤ E*|t|^3) (hy : |y-c*t^2| ≤ F*|t|^3)
    (hsmall : F*|t|+(c+E)^2*|t|^2 ≤ c/2) :
    (c/2)*|t|^2 ≤ y-x^2 := by
  have ht0 := abs_nonneg t
  have ht3 : |t|^3 ≤ |t|^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) ht
  have hxx : |x| ≤ (c+E)*|t|^2 := by
    calc
      |x| = |(x-c*t^2)+c*t^2| := by ring_nf
      _ ≤ |x-c*t^2| + |c*t^2| := by
        simpa only [Real.norm_eq_abs] using norm_add_le (x-c*t^2) (c*t^2)
      _ ≤ E*|t|^3+c*|t|^2 := by
        rw [abs_mul, abs_of_pos hc, abs_pow]
        exact add_le_add_right hx _
      _ ≤ E*|t|^2+c*|t|^2 := add_le_add_right (mul_le_mul_of_nonneg_left ht3 hE) _
      _ = _ := by ring
  have hsq := pow_le_pow_left₀ (abs_nonneg x) hxx 2
  rw [sq_abs, mul_pow] at hsq
  have hyy := (abs_le.mp hy).1
  have hh := mul_le_mul_of_nonneg_right hsmall (sq_nonneg |t|)
  rw [sq_abs] at ⊢
  rw [show |t|^3 = |t|*|t|^2 by ring, sq_abs] at hyy
  rw [sq_abs] at hsq hh
  nlinarith only [hsq,hyy,hh]

theorem p878_physical_variance_lower (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hb1 : b 1 ≠ 0) (t : ℝ) (ht : |t| ≤ R) (ht1 : |t| ≤ 1)
    (hsmall : p878_tailConstant a b R 2*|t|+
      ((b 1)^2+p878_tailConstant a b R 1)^2*|t|^2 ≤ (b 1)^2/2) :
    ((b 1)^2/2)*|t|^2 ≤ p878_variance a b t := by
  unfold p878_variance
  exact p878_variance_from_moment_remainders _ _ _ _ _ t
    (by positivity) (p878_tailConstant_nonneg a b R hR 1)
    (p878_tailConstant_nonneg a b R hR 2) ht1
    (p878_moment_quadratic_remainder a b C R hC hR hCR ha hb t ht 1 (by decide))
    (p878_moment_quadratic_remainder a b C R hC hR hCR ha hb t ht 2 (by decide)) hsmall

#print axioms p878_tailConstant_nonneg
#print axioms p878_moment_quadratic_remainder
#print axioms p878_variance_from_moment_remainders
#print axioms p878_physical_variance_lower
end
end Lanzarini
