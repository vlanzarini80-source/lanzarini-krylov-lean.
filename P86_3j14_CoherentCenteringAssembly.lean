import P86_3j13_CoherentNormalization

namespace Lanzarini
noncomputable section
open PowerSeries

def p86_3j14_F (A B : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (p86_3j5_weight A B)

theorem p86_3j14_weight_ode (A B : ℝ) :
    (1-C A*X)*derivative ℝ (p86_3j14_F A B) =
      C (A+B)*p86_3j14_F A B := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_derivative]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    simp only [p86_3j14_F, PowerSeries.coeff_mk, Nat.cast_one, mul_zero, sub_zero]
    simpa using p86_3j5_weight_step A B 0
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [p86_3j14_F, PowerSeries.coeff_mk]
    push_cast
    have e := p86_3j5_weight_step A B (n+1)
    push_cast at e
    linear_combination e

theorem p86_3j14_reciprocal (A B : ℝ) :
    p86_3j14_F A B * p86_3j14_F A (-2*A-B) = 1 := by
  rw [mul_comm (p86_3j14_F A B) (p86_3j14_F A (-2*A-B))]
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (p86_3j14_F A (-2*A-B)) *
        coeff j (p86_3j14_F A B))]
  simp only [p86_3j14_F, PowerSeries.coeff_mk]
  have e := p86_3j8_coherent_mass_normalization A B n
  simp only [← p86_3j9_reciprocal_weight] at e
  simpa [mul_comm, PowerSeries.coeff_one] using e

theorem p86_3j14_normalization (A B : ℝ) (z h : PowerSeries ℝ)
    (hz0 : constantCoeff z = 0) (hh0 : coeff 0 h = 1)
    (hz : derivative ℝ z = 1-C A*z^2)
    (hh : derivative ℝ h = -(C (A+B))*z*h) :
    h^2 * (p86_3j14_F A B).subst (z^2) = 1 := by
  have hg : constantCoeff (z^2) = 0 := by simp [hz0]
  have hs : HasSubst (z^2) := HasSubst.of_constantCoeff_zero' hg
  have hH := p86_3j14_weight_ode A (-2*A-B)
  have he : A+(-2*A-B) = -(A+B) := by ring
  rw [he, map_neg] at hH
  rw [p86_3j13_amplitude_bridge A B z h (p86_3j14_F A (-2*A-B))
    hz0 hh0 (by simp [p86_3j14_F, p86_3j5_weight]) hz hh hH]
  let S := PowerSeries.substAlgHom (R := ℝ) hs
  have e := congrArg S (p86_3j14_reciprocal A B)
  rw [map_mul, map_one] at e
  dsimp only [S] at e
  rw [PowerSeries.coe_substAlgHom hs] at e
  exact (mul_comm _ _).trans e

theorem p86_3j14_centering (A B : ℝ) (z h : PowerSeries ℝ)
    (hz0 : constantCoeff z = 0) (hh0 : coeff 0 h = 1)
    (hz : derivative ℝ z = 1-C A*z^2)
    (hh : derivative ℝ h = -(C (A+B))*z*h) :
    (1-C A*z^2)*(h^2*z^2*(derivative ℝ (p86_3j14_F A B)).subst (z^2)) =
      C (A+B)*z^2 := by
  have hg : constantCoeff (z^2) = 0 := by simp [hz0]
  have hs : HasSubst (z^2) := HasSubst.of_constantCoeff_zero' hg
  let S := PowerSeries.substAlgHom (R := ℝ) hs
  have e := congrArg S (p86_3j14_weight_ode A B)
  have hc (a : ℝ) : S (C a) = C a := S.commutes a
  have hx : S X = z^2 := PowerSeries.substAlgHom_X hs
  simp only [map_mul, map_sub, map_one, hc, hx] at e
  dsimp only [S] at e
  rw [PowerSeries.coe_substAlgHom hs] at e
  calc
    _ = h^2*z^2*((1-C A*z^2)*(derivative ℝ (p86_3j14_F A B)).subst (z^2)) := by ring
    _ = C (A+B)*z^2*(h^2*(p86_3j14_F A B).subst (z^2)) := by rw [e]; ring
    _ = _ := by rw [p86_3j14_normalization A B z h hz0 hh0 hz hh, mul_one]

#print axioms p86_3j14_weight_ode
#print axioms p86_3j14_reciprocal
#print axioms p86_3j14_normalization
#print axioms p86_3j14_centering
end
end Lanzarini
