import P87_8_PhysicalDeficitTransfer
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

-- Compute the leading coefficients directly from the original recurrence.
theorem p878_coeff_zero (a b : ℕ → ℝ) (j : ℕ) (hj : 0 < j) :
    p876_coeff (p871_power a b) j 0 = 0 := by
  simp [p876_coeff, p871_power, zero_pow (Nat.ne_of_gt hj)]

theorem p878_coeff_one (a b : ℕ → ℝ) (j : ℕ) (hj : 0 < j) :
    p876_coeff (p871_power a b) j 1 = 0 := by
  simp [p876_coeff, Finset.sum_range_succ, p871_power, p871_step,
    zero_pow (Nat.ne_of_gt hj)]

theorem p878_coeff_two (a b : ℕ → ℝ) (j : ℕ) (hj : 0 < j) :
    p876_coeff (p871_power a b) j 2 = (b 1 : ℂ)^2 := by
  simp [p876_coeff, Finset.sum_range_succ, p871_power, p871_step,
    zero_pow (Nat.ne_of_gt hj), Complex.star_def, Complex.conj_ofReal,
    Complex.I_mul_I] <;> ring

-- Explicit physical application of the already certified quotient lemma.
-- The derivative and variance bounds remain hypotheses here.
theorem p878_deficit_cut_bound (M : ℕ) (hM : 1 < M)
    (a b : ℕ → ℝ) (hb : b 1 ≠ 0) (t A B S T c : ℝ)
    (ht : t ≠ 0) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hv : c*|t|^2 ≤ p878_variance a b t)
    (hw : c*|t|^2 ≤ p878_variance a (p877_cut_b M b) t)
    (hd : |deriv (p877_moment a b 1) t -
        deriv (p877_moment a (p877_cut_b M b) 1) t| ≤ A*|t|^(2*M-1))
    (hs : |deriv (p877_moment a b 1) t +
        deriv (p877_moment a (p877_cut_b M b) 1) t| ≤ S*|t|)
    (hy : |deriv (p877_moment a (p877_cut_b M b) 1) t| ≤ T*|t|)
    (he : |p878_variance a b t - p878_variance a (p877_cut_b M b) t| ≤ B*|t|^(2*M)) :
    |p878_deficit a b t - p878_deficit a (p877_cut_b M b) t| ≤
      ((A*S/c+T^2*B/c^2)/(4*(b 1)^2))*|t|^(2*M-2) := by
  let x := deriv (p877_moment a b 1) t
  let y := deriv (p877_moment a (p877_cut_b M b) 1) t
  let V := p878_variance a b t
  let W := p878_variance a (p877_cut_b M b) t
  have hL1 : 2*M-2+1 = 2*M-1 := by omega
  have hL2 : 2*M-2+2 = 2*M := by omega
  have hq := p878_quotient_transfer x y V W t A B S T c (2*M-2)
    ht hc hA hB hS hT hv hw (by rw [hL1]; exact hd) hs hy
    (by rw [hL2]; exact he)
  have hcut : p877_cut_b M b 1 = b 1 := by simp [p877_cut_b,hM]
  unfold p878_deficit
  rw [hcut]
  change |(1-x^2/(4*(b 1)^2*V))-(1-y^2/(4*(b 1)^2*W))| ≤ _
  have hid : (1-x^2/(4*(b 1)^2*V))-(1-y^2/(4*(b 1)^2*W)) =
      -(x^2/V-y^2/W)/(4*(b 1)^2) := by
    simp only [div_mul_eq_div_div]
    ring
  rw [hid,abs_div,abs_neg,abs_of_pos (show 0 < 4*(b 1)^2 by positivity)]
  calc
    _ ≤ ((A*S/c+T^2*B/c^2)*|t|^(2*M-2))/(4*(b 1)^2) :=
      div_le_div_of_nonneg_right hq (by positivity)
    _ = _ := by ring

#print axioms p878_coeff_zero
#print axioms p878_coeff_one
#print axioms p878_coeff_two
#print axioms p878_deficit_cut_bound
end
end Lanzarini
