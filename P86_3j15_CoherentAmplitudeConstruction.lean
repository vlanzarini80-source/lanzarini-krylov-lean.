import P86_3j14_CoherentCenteringAssembly

namespace Lanzarini
noncomputable section
open PowerSeries

def p86_3j15_zCoeff (A : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => ((if n = 0 then 1 else 0) -
      A * ∑ i : Fin (n+1), p86_3j15_zCoeff A i.val *
        p86_3j15_zCoeff A (n-i.val)) / ((n:ℝ)+1)
termination_by n => n
decreasing_by all_goals have := i.isLt; omega

def p86_3j15_z (A : ℝ) : PowerSeries ℝ := PowerSeries.mk (p86_3j15_zCoeff A)

theorem p86_3j15_z_ode (A : ℝ) :
    derivative ℝ (p86_3j15_z A) = 1-C A*(p86_3j15_z A)^2 := by
  ext n
  rw [PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (p86_3j15_z A)*coeff j (p86_3j15_z A))]
  simp only [p86_3j15_z, PowerSeries.coeff_mk]
  rw [p86_3j15_zCoeff]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => p86_3j15_zCoeff A i * p86_3j15_zCoeff A (n-i)) (n+1)]
  exact div_mul_cancel₀ _ hn

theorem p86_3j15_z_unique (A : ℝ) (z v : PowerSeries ℝ)
    (h0 : coeff 0 z = coeff 0 v)
    (hz : derivative ℝ z = 1-C A*z^2)
    (hv : derivative ℝ v = 1-C A*v^2) : z = v := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ k =>
      have e := congrArg (coeff k) hz
      have f := congrArg (coeff k) hv
      rw [PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_C_mul, pow_two, PowerSeries.coeff_mul] at e f
      have hs : (∑ ij ∈ Finset.antidiagonal k, coeff ij.1 z * coeff ij.2 z) =
          ∑ ij ∈ Finset.antidiagonal k, coeff ij.1 v * coeff ij.2 v := by
        apply Finset.sum_congr rfl
        intro ij hij
        have h := Finset.mem_antidiagonal.mp hij
        rw [ih ij.1 (by omega), ih ij.2 (by omega)]
      rw [hs] at e
      have hn : (k : ℝ) + 1 ≠ 0 := by positivity
      exact mul_right_cancel₀ hn (e.trans f.symm)

def p86_3j15_h (A B : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (p86_3j10_linearSolution
    (fun n => coeff n (-(C (A+B))*p86_3j15_z A)) 1)

theorem p86_3j15_h_ode (A B : ℝ) :
    derivative ℝ (p86_3j15_h A B) = -(C (A+B))*p86_3j15_z A*p86_3j15_h A B := by
  rw [mul_comm]
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (p86_3j15_h A B) *
        coeff j (-(C (A+B))*p86_3j15_z A))]
  simp only [p86_3j15_h, PowerSeries.coeff_mk]
  simpa [mul_comm] using p86_3j10_linear_step
    (fun n => coeff n (-(C (A+B))*p86_3j15_z A)) 1 n

theorem p86_3j15_normalization (A B : ℝ) :
    (p86_3j15_h A B)^2 * (p86_3j14_F A B).subst ((p86_3j15_z A)^2) = 1 := by
  apply p86_3j14_normalization
  · simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, p86_3j15_z, p86_3j15_zCoeff]
  · simp [p86_3j15_h, p86_3j10_linearSolution]
  · exact p86_3j15_z_ode A
  · exact p86_3j15_h_ode A B

def p86_3j15_K (A B : ℝ) : PowerSeries ℝ :=
  (p86_3j15_h A B)^2*(p86_3j15_z A)^2*
    (derivative ℝ (p86_3j14_F A B)).subst ((p86_3j15_z A)^2)

theorem p86_3j15_centering (A B : ℝ) :
    (1-C A*(p86_3j15_z A)^2)*p86_3j15_K A B = C (A+B)*(p86_3j15_z A)^2 := by
  unfold p86_3j15_K
  apply p86_3j14_centering
  · simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, p86_3j15_z, p86_3j15_zCoeff]
  · simp [p86_3j15_h, p86_3j10_linearSolution]
  · exact p86_3j15_z_ode A
  · exact p86_3j15_h_ode A B

theorem p86_3j15_velocity (A B : ℝ) (z h : PowerSeries ℝ) (n : ℕ)
    (hz : derivative ℝ z = 1-C A*z^2)
    (hh : derivative ℝ h = -(C (A+B))*z*h) :
    z * derivative ℝ (h*z^n) =
      (h*z^n)*(C (n:ℝ)*(1-C A*z^2)-C (A+B)*z^2) := by
  cases n with
  | zero => simp [hh]; ring
  | succ n =>
    rw [(derivative ℝ).leibniz, (derivative ℝ).leibniz_pow, hz, hh]
    simp [nsmul_eq_mul, smul_eq_mul, pow_succ, map_add]
    <;> ring

theorem p86_3j15_wedge (A B : ℝ) (z h K : PowerSeries ℝ) (i j : ℕ)
    (hz : derivative ℝ z = 1-C A*z^2)
    (hh : derivative ℝ h = -(C (A+B))*z*h)
    (hK : (1-C A*z^2)*K = C (A+B)*z^2) :
    ((C (i:ℝ)-K)*(h*z^i))*derivative ℝ (h*z^j) -
      ((C (j:ℝ)-K)*(h*z^j))*derivative ℝ (h*z^i) = 0 := by
  have hn : z ≠ 0 := by
    intro e
    simp [e] at hz
  apply (mul_eq_zero.mp (show z * _ = 0 from ?_)).resolve_left hn
  rw [mul_sub]
  calc
    _ = ((C (i:ℝ)-K)*(h*z^i))*(z*derivative ℝ (h*z^j)) -
        ((C (j:ℝ)-K)*(h*z^j))*(z*derivative ℝ (h*z^i)) := by ring
    _ = 0 := by
      rw [p86_3j15_velocity A B z h j hz hh, p86_3j15_velocity A B z h i hz hh]
      linear_combination (C (i:ℝ)-C (j:ℝ))*(h*z^i)*(h*z^j)*hK


theorem p86_3j15_h_unique (A B : ℝ) (h : PowerSeries ℝ)
    (h0 : coeff 0 h = 1)
    (hh : derivative ℝ h = -(C (A+B))*p86_3j15_z A*h) :
    h = p86_3j15_h A B := by
  apply p86_3j13_linear_unique (-(C (A+B))*p86_3j15_z A)
  · simpa [p86_3j15_h, p86_3j10_linearSolution] using h0
  · rw [hh, mul_comm]
  · rw [p86_3j15_h_ode, mul_comm]

theorem p86_3j15_amplitude_step (A B : ℝ) (z h : PowerSeries ℝ) (n : ℕ)
    (hz : derivative ℝ z = 1-C A*z^2)
    (hh : derivative ℝ h = -(C (A+B))*z*h) :
    derivative ℝ (h*z^(n+1)) =
      C ((n:ℝ)+1)*(h*z^n) -
        C (A*((n:ℝ)+2)+B)*(h*z^(n+2)) := by
  rw [(derivative ℝ).leibniz, (derivative ℝ).leibniz_pow, hz, hh]
  have htwo : C (2 : ℝ) = (2 : PowerSeries ℝ) := by
    calc
      C (2 : ℝ) = C (1 + 1 : ℝ) := by congr 1 <;> norm_num
      _ = C (1 : ℝ) + C (1 : ℝ) := map_add C 1 1
      _ = 2 := by rw [map_one]; exact one_add_one_eq_two
  simp [nsmul_eq_mul, smul_eq_mul, pow_succ, map_add, map_mul, htwo]
  <;> ring

theorem p86_3j15_terminal_step (A B : ℝ) (z h : PowerSeries ℝ) (n : ℕ)
    (hz : derivative ℝ z = 1-C A*z^2)
    (hh : derivative ℝ h = -(C (A+B))*z*h)
    (ht : A*((n:ℝ)+2)+B = 0) :
    derivative ℝ (h*z^(n+1)) = C ((n:ℝ)+1)*(h*z^n) := by
  rw [p86_3j15_amplitude_step A B z h n hz hh, ht, map_zero, zero_mul, sub_zero]

theorem p86_3j15_constructed_wedge (A B : ℝ) (i j : ℕ) :
    ((C (i:ℝ)-p86_3j15_K A B)*(p86_3j15_h A B*(p86_3j15_z A)^i))*
      derivative ℝ (p86_3j15_h A B*(p86_3j15_z A)^j) -
    ((C (j:ℝ)-p86_3j15_K A B)*(p86_3j15_h A B*(p86_3j15_z A)^j))*
      derivative ℝ (p86_3j15_h A B*(p86_3j15_z A)^i) = 0 :=
  p86_3j15_wedge A B _ _ _ i j (p86_3j15_z_ode A)
    (p86_3j15_h_ode A B) (p86_3j15_centering A B)

#print axioms p86_3j15_h_unique
#print axioms p86_3j15_amplitude_step
#print axioms p86_3j15_terminal_step
#print axioms p86_3j15_constructed_wedge
#print axioms p86_3j15_z_ode
#print axioms p86_3j15_z_unique
#print axioms p86_3j15_h_ode
#print axioms p86_3j15_normalization
#print axioms p86_3j15_centering
#print axioms p86_3j15_velocity
#print axioms p86_3j15_wedge
end
end Lanzarini
