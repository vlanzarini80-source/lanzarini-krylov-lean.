import P87_8zr_BumpData
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology
open Filter

def p878zr_expSum (x : ℝ) : ℝ := ∑' k : ℕ, x^k/(k.factorial:ℝ)
theorem p878zr_factorial_product (n k : ℕ) :
    (n.factorial:ℝ)*(k.factorial:ℝ) ≤ ((n+k).factorial:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+(k+1)=n+k+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    calc
      _ = ((k:ℝ)+1)*((n.factorial:ℝ)*(k.factorial:ℝ)) := by ring
      _ ≤ ((k:ℝ)+1)*((n+k).factorial:ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by gcongr; linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem p878zr_expSum_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ p878zr_expSum x :=
  tsum_nonneg fun _ => by positivity

theorem p878zr_central_lower (m : ℕ) :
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

theorem p878zr_small_prefix_tail (t R : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 0 ≤ R)
    (m : ℕ) (hm : 1 ≤ m) :
    p878zr_bumpDist t R m ≤
      4*p878zr_expSum (8*(2+t)*R)*(2*(m:ℝ)+1)^2*((2*(2+t)*R)^(2*m)/((2*m).factorial:ℝ)) := by
  let x : ℝ := 2*(2+t)*R
  let C : ℝ := 4
  let L : ℝ := C*(2*(m:ℝ)+1)^2*(x^(2*m)/((2*m).factorial:ℝ))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hs : Summable (p878zr_bumpTerm t R m) := by
    refine Summable.of_nonneg_of_le (fun r => p878zr_bump_nonneg t R hR m r) ?_ ((Real.summable_pow_div_factorial (4*x)).mul_left 4)
    · intro r
      refine (p878zr_bump_bound t R ht ht1 hR m r).trans ?_
      change 4*((r:ℝ)+1)^2*(x^r/(r.factorial:ℝ)) ≤ _
      have h : (r:ℝ)+1 ≤ (2:ℝ)^r := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=r))
      have h' : ((r:ℝ)+1)^2 ≤ (4:ℝ)^r := by
        rw [show (4:ℝ)^r=((2:ℝ)^r)^2 by rw [←pow_mul, Nat.mul_comm r 2,pow_mul]; norm_num]
        gcongr
      rw [show (4*x)^r = (4:ℝ)^r*x^r by rw [mul_pow]]
      calc
        _ ≤ 4*(4:ℝ)^r*(x^r/(r.factorial:ℝ)) := by gcongr
        _ = _ := by ring
  have hz : ∑ r ∈ Finset.range (2*m), p878zr_bumpTerm t R m r=0 := by
    apply Finset.sum_eq_zero
    intro r hr
    exact p878zr_bump_zero t R m r (Finset.mem_range.mp hr)
  have he := hs.sum_add_tsum_nat_add (2*m)
  rw [hz,zero_add] at he
  have hterm (k : ℕ) : p878zr_bumpTerm t R m (k+2*m) ≤ L*((4*x)^k/(k.factorial:ℝ)) := by
    have h := p878zr_bump_bound t R ht ht1 hR m (k+2*m)
    have h1 : ((k+2*m:ℕ):ℝ)+1 ≤ ((k:ℝ)+1)*(2*(m:ℝ)+1) := by
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0 ≤ (m:ℝ) by positivity)]
    have h2 : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=k))
    have h3 : (((k+2*m:ℕ):ℝ)+1)^2 ≤ ((2:ℝ)^k * (2*(m:ℝ)+1))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hf : ((2*m).factorial:ℝ)*(k.factorial:ℝ) ≤ ((k+2*m).factorial:ℝ) := by
      simpa [Nat.add_comm] using p878zr_factorial_product (2*m) k
    refine h.trans ?_
    change C*(((k+2*m:ℕ):ℝ)+1)^2*(x^(k+2*m)/((k+2*m).factorial:ℝ)) ≤ _
    calc
      _ ≤ C*((2:ℝ)^k*(2*(m:ℝ)+1))^2*(x^(k+2*m)/((2*m).factorial*(k.factorial:ℝ))) := by gcongr
      _ = _ := by
        dsimp only [L]
        rw [pow_add,mul_pow,show ((2:ℝ)^k)^2=(4:ℝ)^k by rw [←pow_mul,Nat.mul_comm k 2,pow_mul]; norm_num]
        ring
  have hh := ((summable_nat_add_iff (2*m)).2 hs).tsum_le_tsum hterm ((Real.summable_pow_div_factorial (4*x)).mul_left L)
  rw [tsum_mul_left] at hh
  unfold p878zr_bumpDist
  rw [←he]
  refine hh.trans_eq ?_
  change L*p878zr_expSum (4*x)=_
  rw [show 4*x=8*(2+t)*R by dsimp [x]; ring]
  dsimp only [L,C,x]
  ring

theorem p878zr_small_sharp_tail (t R : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 0 ≤ R)
    (m : ℕ) (hm : 1 ≤ m) :
    p878zr_bumpDist t R m ≤
      4*p878zr_expSum (8*(2+t)*R)*(2*(m:ℝ)+1)^3*
        ((((2+t)*R)^2)^m/((m.factorial:ℝ)^2)) := by
  have h := p878zr_small_prefix_tail t R ht ht1 hR m hm
  let x := (2+t)*R
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hf : 0 < (m.factorial:ℝ) := by positivity
  have hF : 0 < ((2*m).factorial:ℝ) := by positivity
  have hc := p878zr_central_lower m
  have he : (2*(2+t)*R)^(2*m)/((2*m).factorial:ℝ) ≤ (2*(m:ℝ)+1)*(x^2)^m/((m.factorial:ℝ)^2) := by
    apply (div_le_div_iff₀ hF (by positivity)).mpr
    rw [show (2*(2+t)*R)^(2*m)=(4:ℝ)^m*(x^2)^m by
      rw [pow_mul,←mul_pow]; congr 1; dsimp [x]; ring]
    have hh := mul_le_mul_of_nonneg_right hc (pow_nonneg (sq_nonneg x) m)
    push_cast at hh
    calc
      _ = ((4:ℝ)^m*((m.factorial:ℝ)^2))*(x^2)^m := by ring
      _ ≤ _ := hh.trans_eq (by ring)
  refine h.trans ?_
  change _ ≤ (4)*p878zr_expSum (8*(2+t)*R)*(2*(m:ℝ)+1)^3*((x^2)^m/((m.factorial:ℝ)^2))
  have hL : 0 ≤ (4)*p878zr_expSum (8*(2+t)*R)*(2*(m:ℝ)+1)^2 :=
    mul_nonneg (mul_nonneg (by positivity) (p878zr_expSum_nonneg _ (by positivity))) (by positivity)
  exact (mul_le_mul_of_nonneg_left he hL).trans_eq (by ring)

end
end Lanzarini
