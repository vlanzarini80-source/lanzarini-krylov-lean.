import P87_8zo_Triangular
import P87_8zn_Critical
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology
open Filter

-- Retain the polynomial in r instead of absorbing it in 4^r.
theorem p878zo_poly_term_bound (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (r : ℕ) :
    p878zl_dataTerm R a b c d r ≤
      (2*A*(1+A))*((r:ℝ)+1)^2*((6*A*R)^r/(r.factorial:ℝ)) := by
  obtain ⟨hk,hq⟩ := p878zl_semi_diff_bound A β hA hβ a b c d ha hc r
  have hr : 0 ≤ (r:ℝ) := by positivity
  have hK : (r:ℝ)^2 ≤ ((r:ℝ)+1)^2 := by gcongr; linarith
  have hQ : (r:ℝ)*((r+1:ℕ):ℝ) ≤ ((r:ℝ)+1)^2 := by push_cast; nlinarith
  unfold p878zl_dataTerm
  calc
    _ ≤ (p878zi_FK A r*(2*A)+p878zi_FQ A r*(2*A))*R^r :=
      mul_le_mul_of_nonneg_right (add_le_add hk hq) (by positivity)
    _ = ((2:ℝ)^r/(r.factorial:ℝ)*((r:ℝ)^2+(r:ℝ)*((r+1:ℕ):ℝ)*A)*(3*A)^r)*(2*A)*R^r := by unfold p878zi_FK p878zi_FQ; ring
    _ ≤ ((2:ℝ)^r/(r.factorial:ℝ)*(((r:ℝ)+1)^2+((r:ℝ)+1)^2*A)*(3*A)^r)*(2*A)*R^r := by gcongr
    _ = _ := by
      rw [show (6*A*R)^r=(2:ℝ)^r*(3*A)^r*R^r by rw [←mul_pow,←mul_pow]; congr 1; ring]
      ring

-- A common physical prefix permits the sharper factorial tail, with
-- polynomial loss only at the lower end of that tail.
theorem p878zo_prefix_sharp_tail (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (hdiag : ∀ n, n < m → a n=c n) (hedge : ∀ n, n ≤ m → b n=d n) :
    p878zl_dataDist R a b c d ≤
      (2*A*(1+A))*p878zm_expSum (24*A*R)*((2*(m:ℝ)+1)^2)*((6*A*R)^(2*m)/((2*m).factorial:ℝ)) := by
  let x : ℝ := 6*A*R
  let C : ℝ := 2*A*(1+A)
  let L : ℝ := C*(2*(m:ℝ)+1)^2*(x^(2*m)/((2*m).factorial:ℝ))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hs := p878zl_data_summable A β R hA hβ hR a b c d ha hc
  have hz : ∑ r ∈ Finset.range (2*m), p878zl_dataTerm R a b c d r=0 := by
    apply Finset.sum_eq_zero
    intro r hr
    obtain ⟨hk,hq⟩ := p878zl_prefix_local A β hA hβ a b c d ha hc m r hdiag hedge (Finset.mem_range.mp hr)
    simp [p878zl_dataTerm,hk,hq]
  have he := hs.sum_add_tsum_nat_add (2*m)
  rw [hz,zero_add] at he
  have hterm (k : ℕ) : p878zl_dataTerm R a b c d (k+2*m) ≤ L*((4*x)^k/(k.factorial:ℝ)) := by
    have h := p878zo_poly_term_bound A β R hA hβ hR a b c d ha hc (k+2*m)
    have h1 : ((k+2*m:ℕ):ℝ)+1 ≤ ((k:ℝ)+1)*(2*(m:ℝ)+1) := by
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (show 0 ≤ (m:ℝ) by positivity)]
    have h2 : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=k))
    have h3 : (((k+2*m:ℕ):ℝ)+1)^2 ≤ ((2:ℝ)^k * (2*(m:ℝ)+1))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hf : ((2*m).factorial:ℝ)*(k.factorial:ℝ) ≤ ((k+2*m).factorial:ℝ) := by
      simpa [Nat.add_comm] using p878zm_factorial_product (2*m) k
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
  unfold p878zl_dataDist
  rw [←he]
  refine hh.trans_eq ?_
  change L*p878zm_expSum (4*x)=_
  rw [show 4*x=24*A*R by dsimp [x]; ring]
  dsimp only [L,C,x]
  ring

theorem p878zo_diag_sharp_tail (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (m : ℕ) (hm : 1 ≤ m) :
    p878zl_dataDist R (p878zk_bump m) (p878zl_baseEdge β) p878zk_flat (p878zl_baseEdge β) ≤
      (2*A*(1+A))*p878zm_expSum (24*A*R)*(2*(m:ℝ)+1)^3*
        (((3*A*R)^2)^m/((m.factorial:ℝ)^2)) := by
  have h := p878zo_prefix_sharp_tail A β R hA hβ hR _ _ _ _
    (p878zl_diag_admissible A β hA hβA m hm) (p878zl_flat_admissible A β hA hβA) m
    (fun n hn => by simp [p878zk_bump,p878zk_flat,show n ≠ m by omega]) (fun n hn => rfl)
  let x := 3*A*R
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hf : 0 < (m.factorial:ℝ) := by positivity
  have hF : 0 < ((2*m).factorial:ℝ) := by positivity
  have hc := p878zn_central_lower m
  have he : (6*A*R)^(2*m)/((2*m).factorial:ℝ) ≤ (2*(m:ℝ)+1)*(x^2)^m/((m.factorial:ℝ)^2) := by
    apply (div_le_div_iff₀ hF (by positivity)).mpr
    rw [show (6*A*R)^(2*m)=(4:ℝ)^m*(x^2)^m by
      rw [pow_mul,←mul_pow]; congr 1; dsimp [x]; ring]
    have hh := mul_le_mul_of_nonneg_right hc (pow_nonneg (sq_nonneg x) m)
    push_cast at hh
    calc
      _ = ((4:ℝ)^m*((m.factorial:ℝ)^2))*(x^2)^m := by ring
      _ ≤ _ := hh.trans_eq (by ring)
  refine h.trans ?_
  change _ ≤ (2*A*(1+A))*p878zm_expSum (24*A*R)*(2*(m:ℝ)+1)^3*((x^2)^m/((m.factorial:ℝ)^2))
  have hL : 0 ≤ (2*A*(1+A))*p878zm_expSum (24*A*R)*(2*(m:ℝ)+1)^2 :=
    mul_nonneg (mul_nonneg (by positivity) (p878zm_expSum_nonneg _ (by positivity))) (by positivity)
  exact (mul_le_mul_of_nonneg_left he hL).trans_eq (by ring)

end
end Lanzarini
