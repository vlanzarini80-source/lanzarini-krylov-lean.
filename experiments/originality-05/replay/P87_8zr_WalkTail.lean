import P87_8zr_Critical
import P87_8zr_Mandatory
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology
open Filter

-- The precise coefficient estimate that must be discharged by the
-- physical path expansion. Unlike the 2+t estimate it retains 2m
-- mandatory traversals and pays the combinatorial factor only for extras.
def p878zr_walkBound (R : ℝ) (m s : ℕ) : ℝ :=
  2*((2*m+s+1:ℕ):ℝ)*((2*m+s+1).choose (2*m+1):ℝ)*
    (3:ℝ)^s*((2:ℝ)^(2*m+s)/((2*m+s).factorial:ℝ))*R^(2*m+s)

theorem p878zr_walkBound_factorial (R : ℝ) (hR : 0 ≤ R) (m s : ℕ) :
    p878zr_walkBound R m s ≤
      2*(2*(m:ℝ)+1)^2*(R^(2*m)/(m.factorial:ℝ)^2)*
        ((24*R)^s/(s.factorial:ℝ)) := by
  let n := 2*m+s
  have hf : ((n+1).choose (2*m+1):ℝ)*((2*m+1).factorial:ℝ)*(s.factorial:ℝ) =
      ((n+1).factorial:ℝ) := by
    exact_mod_cast (show (n+1).choose (2*m+1)*(2*m+1).factorial*s.factorial=(n+1).factorial by
      simpa [show n+1-(2*m+1)=s by dsimp [n]; omega] using
        Nat.choose_mul_factorial_mul_factorial (n:=n+1) (k:=2*m+1) (by dsimp [n]; omega))
  have hdiv : ((n+1).choose (2*m+1):ℝ)/(n.factorial:ℝ) =
      ((n:ℝ)+1)/(((2*m+1).factorial:ℝ)*(s.factorial:ℝ)) := by
    rw [show (n+1).factorial=(n+1)*n.factorial by exact Nat.factorial_succ n] at hf
    push_cast at hf
    field_simp
    nlinarith only [hf]
  have hcent : (4:ℝ)^m/((2*m+1).factorial:ℝ) ≤ 1/(m.factorial:ℝ)^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := p878zr_central_lower m
    rw [Nat.factorial_succ]
    push_cast at *
    simpa [mul_comm] using hh
  have hlin : (n:ℝ)+1 ≤ (2*(m:ℝ)+1)*(2:ℝ)^s := by
    have h : (s:ℝ)+1 ≤ (2:ℝ)^s := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=s))
    have hh : (n:ℝ)+1 ≤ (2*(m:ℝ)+1)*((s:ℝ)+1) := by
      dsimp [n]; push_cast
      nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (show 0 ≤ (s:ℝ) by positivity)]
    exact hh.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hsq : ((n:ℝ)+1)^2 ≤ (2*(m:ℝ)+1)^2*(4:ℝ)^s := by
    calc
      _ ≤ ((2*(m:ℝ)+1)*(2:ℝ)^s)^2 := by gcongr
      _ = _ := by
        rw [mul_pow,←pow_mul,Nat.mul_comm s 2,pow_mul]; norm_num
  change 2*((n+1:ℕ):ℝ)*((n+1).choose (2*m+1):ℝ)*(3:ℝ)^s*((2:ℝ)^n/(n.factorial:ℝ))*R^n ≤ _
  rw [show 2*((n+1:ℕ):ℝ)*((n+1).choose (2*m+1):ℝ)*(3:ℝ)^s*((2:ℝ)^n/(n.factorial:ℝ))*R^n =
      2*((n:ℝ)+1)*(((n+1).choose (2*m+1):ℝ)/(n.factorial:ℝ))*(3:ℝ)^s*(2:ℝ)^n*R^n by push_cast; ring]
  rw [hdiv]
  have hn : n=2*m+s := rfl
  rw [show (2:ℝ)^n=(4:ℝ)^m*2^s by rw [hn,pow_add,pow_mul]; norm_num,
      show R^n=R^(2*m)*R^s by rw [hn,pow_add]]
  calc
    _ = 2*((n:ℝ)+1)^2*((4:ℝ)^m/((2*m+1).factorial:ℝ))*
        R^(2*m)*((6*R)^s/(s.factorial:ℝ)) := by
      rw [show (6*R)^s=(3:ℝ)^s*2^s*R^s by rw [←mul_pow,←mul_pow]; norm_num]
      ring
    _ ≤ 2*((2*(m:ℝ)+1)^2*(4:ℝ)^s)*(1/(m.factorial:ℝ)^2)*
        R^(2*m)*((6*R)^s/(s.factorial:ℝ)) := by gcongr
    _ = _ := by
      rw [show (24*R)^s=(4:ℝ)^s*(6*R)^s by rw [←mul_pow]; congr 1; ring]
      ring

-- Conditional only: the matrix coefficient -> word-sum bound remains
-- a separate obligation, which must not be inferred from this theorem.
theorem p878zr_walk_tail_if (t R : ℝ) (hR : 0 ≤ R) (m : ℕ)
    (hpath : ∀ s, p878zr_bumpTerm t R m (2*m+s) ≤ p878zr_walkBound R m s) :
    p878zr_bumpDist t R m ≤
      2*(2*(m:ℝ)+1)^2*(R^(2*m)/(m.factorial:ℝ)^2)*p878zr_expSum (24*R) := by
  let L := 2*(2*(m:ℝ)+1)^2*(R^(2*m)/(m.factorial:ℝ)^2)
  have hterm (s : ℕ) : p878zr_bumpTerm t R m (s+2*m) ≤ L*((24*R)^s/(s.factorial:ℝ)) := by
    rw [Nat.add_comm s (2*m)]
    exact (hpath s).trans (p878zr_walkBound_factorial R hR m s)
  have hs : Summable (fun s : ℕ => p878zr_bumpTerm t R m (s+2*m)) :=
    Summable.of_nonneg_of_le (fun s => p878zr_bump_nonneg t R hR m _) hterm
      ((Real.summable_pow_div_factorial (24*R)).mul_left L)
  have hf : Summable (p878zr_bumpTerm t R m) := (summable_nat_add_iff (2*m)).mp hs
  have he := hf.sum_add_tsum_nat_add (2*m)
  have hz : ∑ r ∈ Finset.range (2*m), p878zr_bumpTerm t R m r=0 :=
    Finset.sum_eq_zero fun r hr => p878zr_bump_zero t R m r (Finset.mem_range.mp hr)
  rw [hz,zero_add] at he
  unfold p878zr_bumpDist
  rw [←he]
  have hh := hs.tsum_le_tsum hterm ((Real.summable_pow_div_factorial (24*R)).mul_left L)
  rw [tsum_mul_left] at hh
  exact hh

end
end Lanzarini
