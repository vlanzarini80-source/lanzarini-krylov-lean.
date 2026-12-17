import Mathlib
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000

def p878zd_G (m i : ℕ) : ℝ :=
  -((-1:ℝ)^(m-i))*2*i*((i:ℝ)-1) /
    ((2*(m:ℝ)-1)*(i.factorial:ℝ)*((2*m-i).factorial:ℝ))

theorem p878zd_step (m i : ℕ) (hi : i < m) :
    (-1:ℝ)^(m-i)*(2*i)/((i.factorial:ℝ)*((2*m-i).factorial:ℝ)) =
    p878zd_G m (i+1) - p878zd_G m i := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h : (2*(m:ℝ)-1) ≠ 0 := by
    have : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have hmi : 0 < 2*(m:ℝ)-i := by
    have : (i:ℝ) < m := by exact_mod_cast hi
    linarith
  have e : ((2*m-i).factorial:ℝ) =
      (2*(m:ℝ)-i)*((2*m-(i+1)).factorial:ℝ) := by
    conv => lhs; rw [show 2*m-i=2*m-(i+1)+1 by omega,Nat.factorial_succ]
    rw [Nat.cast_mul,show 2*m-(i+1)+1=2*m-i by omega,Nat.cast_sub (by omega)]
    push_cast
    rfl
  unfold p878zd_G
  rw [e,Nat.factorial_succ,show m-i=m-(i+1)+1 by omega,pow_succ]
  push_cast
  have hf : (i.factorial:ℝ) ≠ 0 := by positivity
  have hg : ((2*m-(i+1)).factorial:ℝ) ≠ 0 := by positivity
  field_simp [h]
  ring

theorem p878zd_sum (m : ℕ) (hm : 1 ≤ m) :
    (m:ℝ)/(m.factorial:ℝ)^2 +
    (∑ i ∈ Finset.range m, (-1:ℝ)^(m-i)*(2*i)/
      ((i.factorial:ℝ)*((2*m-i).factorial:ℝ))) =
    (m:ℝ)/((2*(m:ℝ)-1)*(m.factorial:ℝ)^2) := by
  rw [Finset.sum_congr (s₂:=Finset.range m) rfl
    (fun i hi => p878zd_step m i (Finset.mem_range.mp hi)),Finset.sum_range_sub]
  have hl : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh : 2*(m:ℝ)-1 ≠ 0 := by linarith
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  simp only [p878zd_G,Nat.sub_self,pow_zero,show 2*m-m=m by omega,Nat.cast_zero,
    mul_zero,zero_mul,zero_div,sub_zero]
  field_simp [hh]
  ring_nf
  field_simp [show -(1:ℝ)+(m:ℝ)*2 ≠ 0 by linarith]
  <;> ring
#print axioms p878zd_step
#print axioms p878zd_sum
end
end Lanzarini
