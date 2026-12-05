import P86_3i4_Equation8

namespace Lanzarini
noncomputable section

-- Quadratic comparison recurrence: polynomial increment identity.
theorem p86_3j_quadratic_increment (A B : ℝ) (n : ℕ) :
    p86_3e_q A B (n+1) = ((n:ℝ)+1)*(A*(n:ℝ)+A+B) := by
  simp [p86_3e_q, Nat.cast_add]
  ring

-- Coherent recurrence numerator, without division by amplitudes.
theorem p86_3j_coherent_velocity (A B z h hp zp : ℝ) (n : ℕ)
    (hz : zp = 1-A*z^2) (hh : hp = -(A+B)*z*h) :
    hp*z^(n+1) + h*((n:ℝ)+1)*z^n*zp =
      h*z^n*((n:ℝ)+1 - p86_3e_q A B (n+2)/((n:ℝ)+2)*z^2) := by
  rw [hz, hh, pow_succ]
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  have hq : p86_3e_q A B (n+2)/((n:ℝ)+2) = A*((n:ℝ)+2)+B := by
    simp only [p86_3e_q, Nat.cast_add, Nat.cast_ofNat]
    field_simp
    <;> ring
  rw [hq]
  ring

-- Physical Plucker identity, including site zero.
theorem p86_3j_physical_plucker (N : ℕ) (b : Fin N → ℝ)
    (i j l : Fin N) (t : ℝ) :
    p86_3b_u N (fun _ => 0) b (fun k => if k.val = 0 then 1 else 0) l 0 t *
      p86_3i2_wedge N b i j 0 t =
    p86_3b_u N (fun _ => 0) b (fun k => if k.val = 0 then 1 else 0) i 0 t *
      p86_3i2_wedge N b l j 0 t -
    p86_3b_u N (fun _ => 0) b (fun k => if k.val = 0 then 1 else 0) j 0 t *
      p86_3i2_wedge N b l i 0 t := by
  simp only [p86_3i2_wedge, p86_3b_wedge, p86_3b_product]
  ring

-- Upper first-row competitors: vanishing jets through the critical order.
theorem p86_3j_upper_first_row (N : ℕ) (b : Fin N → ℝ)
    (i j : Fin N) (r k : ℕ) (hi : i.val = 1)
    (hj : r+2 < j.val) (hk : k ≤ r+4) :
    iteratedDeriv k (p86_3i2_wedge N b i j 0) 0 = 0 := by
  exact p86_3i2_below_critical N b i j hi (by omega) k (by omega)

#print axioms p86_3j_quadratic_increment
#print axioms p86_3j_coherent_velocity
#print axioms p86_3j_physical_plucker
#print axioms p86_3j_upper_first_row
end
end Lanzarini
