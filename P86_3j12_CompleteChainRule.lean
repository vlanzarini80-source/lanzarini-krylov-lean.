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
    have hc : (PowerSeries.C a : PowerSeries ℝ).subst g = PowerSeries.C a := by
      rw [← PowerSeries.coe_substAlgHom hs]
      exact (PowerSeries.substAlgHom hs).commutes a
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_X_pow, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X,
      PowerSeries.subst_mul hs, PowerSeries.subst_pow hs,
      PowerSeries.subst_X hs, hc]
    rw [(PowerSeries.derivative ℝ).leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero,
      (PowerSeries.derivative ℝ).leibniz_pow]
    simp [nsmul_eq_mul, smul_eq_mul, ← PowerSeries.coe_substAlgHom hs]
    <;> ring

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
