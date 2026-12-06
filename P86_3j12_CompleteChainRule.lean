import P86_3j11_FormalChainRule

namespace Lanzarini
noncomputable section
open PowerSeries

theorem p86_3j12_polynomial_chain (p : Polynomial ℝ) (g : PowerSeries ℝ)
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.derivative ℝ ((p : PowerSeries ℝ).subst g) =
      ((p.derivative : PowerSeries ℝ).subst g) * PowerSeries.derivative ℝ g := by
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.coe_add, Polynomial.derivative_add, PowerSeries.subst_add hs,
      map_add, hp, hq, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      simp [PowerSeries.subst_coe hs]
    | succ n ih =>
      simp only [pow_succ, ← mul_assoc, Polynomial.derivative_mul,
        Polynomial.coe_add, Polynomial.coe_mul, PowerSeries.subst_add hs,
        PowerSeries.subst_mul hs, PowerSeries.subst_X hs,
        Polynomial.derivative_X, Polynomial.coe_one, mul_one,
        PowerSeries.derivative_X]
      rw [PowerSeries.derivativeFun_mul] <;> simp_all [smul_eq_mul] <;> ring

theorem p86_3j12_chain (f g : PowerSeries ℝ)
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.derivative ℝ (f.subst g) =
      (PowerSeries.derivative ℝ f).subst g * PowerSeries.derivative ℝ g := by
  ext n
  rw [p86_3j11_derivative_subst_trunc_coeff f g hg n,
    p86_3j12_polynomial_chain _ g hg]
  rw [← PowerSeries.trunc_derivative f (n+1)]
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hi : ij.1 < n+1 := by
    have hh := Finset.mem_antidiagonal.mp hij
    omega
  rw [← p86_3j11_subst_trunc_coeff (PowerSeries.derivative ℝ f) g hg (n+1) ij.1 hi]

#print axioms p86_3j12_polynomial_chain
#print axioms p86_3j12_chain
end
end Lanzarini
