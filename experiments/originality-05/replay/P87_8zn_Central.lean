import P87_8zm_Critical
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology
open Filter

theorem p878zn_central_lower (m : ℕ) :
    (4:ℝ)^m*((m.factorial:ℝ)^2) ≤ ((2*m+1:ℕ):ℝ)*((2*m).factorial:ℝ) := by
  have hh : (2:ℕ)^(2*m) ≤ (2*m+1)*(2*m).choose m := by
    rw [←Nat.sum_range_choose]
    calc
      _ ≤ ∑ _k ∈ Finset.range (2*m+1), (2*m).choose m := by
        apply Finset.sum_le_sum
        intro k hk
        simpa [show 2*m/2=m by omega] using Nat.choose_le_middle k (2*m)
      _ = _ := by simp
  have hc : ((2*m).choose m:ℝ)*(m.factorial:ℝ)*(m.factorial:ℝ)=((2*m).factorial:ℝ) := by
    exact_mod_cast (show (2*m).choose m * m.factorial * m.factorial = (2*m).factorial by
      simpa [show 2*m-m=m by omega] using Nat.choose_mul_factorial_mul_factorial (n:=2*m) (k:=m) (by omega))
  have hr : (4:ℝ)^m ≤ ((2*m+1:ℕ):ℝ)*((2*m).choose m:ℝ) := by
    have hh' : (2:ℝ)^(2*m) ≤ ((2*m+1:ℕ):ℝ)*((2*m).choose m:ℝ) := by exact_mod_cast hh
    simpa [pow_mul, show (2:ℝ)^2=4 by norm_num] using hh'
  calc
    _ ≤ (((2*m+1:ℕ):ℝ)*((2*m).choose m:ℝ))*((m.factorial:ℝ)^2) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by rw [←hc]; ring

theorem p878zn_central_tail (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) (m : ℕ) :
    p878zm_tailBound A R m ≤
      ((2*A*(1+A))*p878zm_expSum (24*A*R))*
        (((2*m+1:ℕ):ℝ)*((12*A*R)^2)^m/((m.factorial:ℝ)^2)) := by
  let L : ℝ := (2*A*(1+A))*p878zm_expSum (24*A*R)
  have hL : 0 ≤ L := mul_nonneg (by positivity) (p878zm_expSum_nonneg _ (by positivity))
  unfold p878zm_tailBound
  apply mul_le_mul_of_nonneg_left _ hL
  have hf : 0 < (m.factorial:ℝ) := by positivity
  have hF : 0 < ((2*m).factorial:ℝ) := by positivity
  have h := p878zn_central_lower m
  rw [div_le_div_iff₀ hF (by positivity)]
  have he : (24*A*R)^(2*m) = (4:ℝ)^m*((12*A*R)^2)^m := by
    rw [pow_mul,←mul_pow]
    congr 1
    ring
  rw [he]
  calc
    _ = ((4:ℝ)^m*((m.factorial:ℝ)^2))*((12*A*R)^2)^m := by ring
    _ ≤ (((2*m+1:ℕ):ℝ)*((2*m).factorial:ℝ))*((12*A*R)^2)^m :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

end
end Lanzarini
