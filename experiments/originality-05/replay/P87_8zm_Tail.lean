import P87_8zl_DiscConsequences
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology
open Filter
set_option maxHeartbeats 2000000

def p878zm_expSum (x : ℝ) : ℝ := ∑' k : ℕ, x^k/(k.factorial:ℝ)
def p878zm_tailBound (A R : ℝ) (m : ℕ) : ℝ :=
  (2*A*(1+A))*p878zm_expSum (24*A*R)*((24*A*R)^(2*m)/((2*m).factorial:ℝ))

theorem p878zm_factorial_product (n k : ℕ) :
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

theorem p878zm_expSum_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ p878zm_expSum x :=
  tsum_nonneg fun _ => by positivity

theorem p878zm_expSum_ge (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    x^k/(k.factorial:ℝ) ≤ p878zm_expSum x :=
  (Real.summable_pow_div_factorial x).le_tsum k (fun _ _ => by positivity)

theorem p878zm_tail_upper (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) (m : ℕ) :
    (∑' k : ℕ, p878zl_majorant A R (k+2*m)) ≤ p878zm_tailBound A R m := by
  let x : ℝ := 24*A*R
  let C : ℝ := 2*A*(1+A)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let L : ℝ := C*(x^(2*m)/((2*m).factorial:ℝ))
  have hs : Summable (fun k : ℕ => L*(x^k/(k.factorial:ℝ))) :=
    (Real.summable_pow_div_factorial x).mul_left L
  have hterm (k : ℕ) : p878zl_majorant A R (k+2*m) ≤ L*(x^k/(k.factorial:ℝ)) := by
    change C*(x^(k+2*m)/((k+2*m).factorial:ℝ)) ≤ _
    have hf := p878zm_factorial_product (2*m) k
    have hh : ((2*m).factorial:ℝ)*(k.factorial:ℝ) ≤ ((k+2*m).factorial:ℝ) := by simpa [Nat.add_comm] using hf
    apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity) hh) hC)
    apply le_of_eq
    rw [pow_add]
    dsimp only [L]
    ring
  have h := ((summable_nat_add_iff (2*m)).2 (p878zl_majorant_summable A R)).tsum_le_tsum hterm hs
  rw [tsum_mul_left] at h
  change _ ≤ L*p878zm_expSum x at h
  exact h.trans (le_of_eq (by change L*p878zm_expSum x = C*p878zm_expSum x*(x^(2*m)/((2*m).factorial:ℝ)); dsimp only [L]; ring))

-- Arbitrarily fast geometric upper estimates for the physical disturbance.
theorem p878zm_tail_geometric (A R q : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) (hq : 0 < q) (hq1 : q ≤ 1) (m : ℕ) :
    p878zm_tailBound A R m ≤
      ((2*A*(1+A))*p878zm_expSum (24*A*R)*p878zm_expSum (24*A*R/q))*q^m := by
  let x := 24*A*R
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h := p878zm_expSum_ge (x/q) (by positivity) (2*m)
  have hpow : q^(2*m) ≤ q^m := by
    rw [two_mul,pow_add]
    calc
      q^m*q^m ≤ q^m*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le hq1) (by positivity)
      _ = _ := mul_one _
  have he : x^(2*m)/((2*m).factorial:ℝ) =
      ((x/q)^(2*m)/((2*m).factorial:ℝ))*q^(2*m) := by
    rw [div_pow]; field_simp
  have hK : 0 ≤ (2*A*(1+A))*p878zm_expSum x :=
    mul_nonneg (by positivity) (p878zm_expSum_nonneg x hx)
  have hE := p878zm_expSum_nonneg (x/q) (by positivity)
  unfold p878zm_tailBound
  change _ * (x^(2*m)/((2*m).factorial:ℝ)) ≤ _ * q^m
  rw [he]
  calc
    _ ≤ (2*A*(1+A))*p878zm_expSum x*(p878zm_expSum (x/q)*q^(2*m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) hK
    _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hE)

end
end Lanzarini
