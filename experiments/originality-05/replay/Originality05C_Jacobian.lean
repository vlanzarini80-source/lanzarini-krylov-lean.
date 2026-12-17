import Originality05C_Bounds
import Originality05C_Monomial
namespace Lanzarini.Originality05C
open Finset
noncomputable section

theorem product_pow_le {n : ℕ} (x : Fin n → ℝ) (e : Fin n → ℕ) (A : ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ A^2) :
    (∏ i, x i ^ e i) ≤ (A^2)^(∑ i, e i) := by
  calc
    _ ≤ ∏ i, (A^2)^e i := Finset.prod_le_prod (fun i _ => pow_nonneg (hx i).1 _)
      (fun i _ => pow_le_pow_left₀ (hx i).1 (hx i).2 _)
    _ = _ := by rw [← Finset.prod_pow_eq_pow_sum]

theorem partial_zero_of_exponent_zero {n : ℕ} (e : Fin n → ℕ) (x : Fin n → ℝ)
    (j : Fin n) (h : e j=0) : monomialPartial e x j=0 := by
  simp [monomialPartial,h]

theorem partial_residual {n : ℕ} (e : Fin n → ℕ) (x : Fin n → ℝ)
    (j : Fin n) (he : ∀ i, i ≤ j → 1 ≤ e i) :
    monomialPartial e x j =
      (e j:ℝ)*(∏ i ∈ (univ.filter (fun i => i < j)), x i) *
        ∏ i, x i^(e i - if i ≤ j then 1 else 0) := by
  let r : Fin n → ℕ := fun i => e i - if i ≤ j then 1 else 0
  have hh (i : Fin n) : e i = r i+(if i ≤ j then 1 else 0) := by
    dsimp [r]
    split
    · have := he i ‹i ≤ j›
      omega
    · omega
  have hprod : (∏ i ∈ univ.erase j, x i ^ e i) =
      (∏ i ∈ univ.erase j, x i ^ r i) *
      (∏ i ∈ univ.erase j, if i < j then x i else 1) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have hne : i ≠ j := (mem_erase.mp hi).1
    rw [hh i, pow_add]
    by_cases h : i < j
    · simp [h, le_of_lt h]
    · have hnot : ¬ i ≤ j := fun hle => hne (le_antisymm hle (le_of_not_gt h))
      simp [h,hnot]
  have hfilter :
      (univ.erase j).filter (fun i : Fin n => i < j) =
        univ.filter (fun i : Fin n => i < j) := by
    ext i
    simp
    intro h
    exact ne_of_lt h
  have hprefix : (∏ i ∈ univ.erase j, if i < j then x i else 1) =
      ∏ i ∈ univ.filter (fun i => i < j), x i := by
    rw [← prod_filter,hfilter]
  have hj : r j=e j-1 := by simp [r]
  have hfull := Finset.prod_erase_mul (univ : Finset (Fin n)) (fun i => x i^r i) (mem_univ j)
  unfold monomialPartial
  rw [hprod,hprefix,← hfull]
  dsimp only
  rw [hj]
  ring

#print axioms product_pow_le
#print axioms partial_zero_of_exponent_zero
#print axioms partial_residual

theorem partial_residual_degree {n : ℕ} (e : Fin n → ℕ) (j : Fin n)
    (he : ∀ i, i ≤ j → 1 ≤ e i) (hs : ∑ i, e i = n) :
    (∑ i, (e i - if i ≤ j then 1 else 0)) = n-1-j.val := by
  have hh (i : Fin n) : e i = (e i - if i ≤ j then 1 else 0)+(if i ≤ j then 1 else 0) := by
    split
    · have := he i ‹i ≤ j›
      omega
    · omega
  have hc : (∑ i : Fin n, if i ≤ j then (1:ℕ) else 0) = j.val+1 := by
    rw [sum_boole]
    have h : (univ.filter (fun i : Fin n => i ≤ j)) = Finset.Iic j := by ext i; simp
    rw [h,Fin.card_Iic]
    simp
  have h := Finset.sum_congr (s₁:=univ) rfl (fun i _ => hh i)
  rw [sum_add_distrib,hs,hc] at h
  omega

theorem pathJacobian_ratio {ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → ℝ)
    (e : ι → Fin n → ℕ) (x : Fin n → ℝ) (j : Fin n)
    (A β H Q : ℝ) (hβ : 0 < β) (hH : 0 < H)
    (hx : ∀ i, β^2 ≤ x i ∧ x i ≤ A^2)
    (hQ : (β^2)^(n-1-j.val) ≤ Q)
    (hcount : (s.filter (fun w => e w j ≠ 0)).card ≤ (2*n).choose (n-1-j.val))
    (hdeg : ∀ w ∈ s, ∑ i, e w i = n)
    (hpre : ∀ w ∈ s, e w j ≠ 0 → ∀ i, i ≤ j → 1 ≤ e w i)
    (hcross : ∀ w ∈ s, e w j ≤ n-j.val)
    (hcoeff : ∀ w ∈ s, e w j ≠ 0 → |c w| ≤ H*(2*(n-1-j.val:ℕ)+1)) :
    |pathJacobian s c e x j| /
      (H*(∏ i ∈ univ.filter (fun i => i < j), x i)*Q) ≤
      ((n-j.val:ℕ):ℝ)*(2*(n-1-j.val:ℕ)+1)*
        ((2*n).choose (n-1-j.val):ℝ)*(A/β)^(2*(n-1-j.val)) := by
  let k := n-1-j.val
  let S := s.filter (fun w => e w j ≠ 0)
  let P := ∏ i ∈ univ.filter (fun i => i < j), x i
  have hxn (i) : 0 < x i := lt_of_lt_of_le (by positivity : 0 < β^2) (hx i).1
  have hP : 0 < P := prod_pos (fun i _ => hxn i)
  have hQp : 0 < Q := lt_of_lt_of_le (by positivity : 0 < (β^2)^k) hQ
  have hA : 0 ≤ (A/β)^(2*k) := by rw [pow_mul]; positivity
  have hnorm : 0 < H*P*Q := by positivity
  have heq : pathJacobian s c e x j = ∑ w ∈ S, c w * monomialPartial (e w) x j := by
    unfold pathJacobian S
    rw [sum_filter]
    apply sum_congr rfl
    intro w hw
    split
    · rfl
    · rename_i h
      rw [partial_zero_of_exponent_zero _ _ _ (by simpa using h)]
      simp
  rw [heq]
  have hterm (w) (hw : w ∈ S) :
      |c w * monomialPartial (e w) x j| ≤
        (H*P*Q)*(((n-j.val:ℕ):ℝ)*(2*(k:ℝ)+1)*(A/β)^(2*k)) := by
    have hm := mem_filter.mp hw
    rw [partial_residual _ _ _ (hpre w hm.1 hm.2),abs_mul]
    change |c w| * |(e w j:ℝ)*P*(∏ i, x i^(e w i-if i≤j then 1 else 0))| ≤ _
    rw [abs_of_nonneg (show 0 ≤ (e w j:ℝ)*P*(∏ i, x i^(e w i-if i≤j then 1 else 0)) by
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP.le) (prod_nonneg (fun i _ => pow_nonneg (hxn i).le _)))]
    have hb := product_pow_le x (fun i => e w i-if i≤j then 1 else 0) A
      (fun i => ⟨(hxn i).le,(hx i).2⟩)
    rw [partial_residual_degree _ _ (hpre w hm.1 hm.2) (hdeg w hm.1)] at hb
    have hh : (A^2)^k ≤ Q*(A/β)^(2*k) := by
      calc
        _ = (β^2)^k*(A/β)^(2*k) := by
          rw [pow_mul (A/β) 2 k, ← mul_pow]
          congr 1
          field_simp
          <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hQ hA
    have hcoef := hcoeff w hm.1 hm.2
    have hcrossR : (e w j:ℝ) ≤ ((n-j.val:ℕ):ℝ) := by exact_mod_cast hcross w hm.1
    calc
      _ ≤ (H*(2*(k:ℝ)+1))*(((n-j.val:ℕ):ℝ)*P*(Q*(A/β)^(2*k))) := by
        apply mul_le_mul hcoef
        · exact mul_le_mul (mul_le_mul_of_nonneg_right hcrossR hP.le) (hb.trans hh)
            (prod_nonneg (fun i _ => pow_nonneg (hxn i).le _)) (by positivity)
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP.le) (prod_nonneg (fun i _ => pow_nonneg (hxn i).le _))
        · positivity
      _ = _ := by ring
  have hM := finite_jacobian_majorant S (fun w => c w * monomialPartial (e w) x j)
    (H*P*Q) (((n-j.val:ℕ):ℝ)*(2*(k:ℝ)+1)*(A/β)^(2*k))
    ((2*n).choose k) hnorm (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hA) hcount hterm
  exact hM.trans_eq (by ring)

#print axioms partial_residual_degree
#print axioms pathJacobian_ratio


theorem pivot_product_split {n : ℕ} (x : Fin n → ℝ) (j : Fin n) (β : ℝ)
    (hx : ∀ i, β^2 ≤ x i) :
    ∃ Q : ℝ, (β^2)^(n-1-j.val) ≤ Q ∧
      (∏ i ∈ univ.filter (fun i : Fin n => i.val < n-1), x i) =
      (∏ i ∈ univ.filter (fun i => i < j), x i)*Q := by
  let s : Finset (Fin n) := univ.filter (fun i : Fin n => i.val < n-1)
  let t := s.filter (fun i : Fin n => i < j)
  let u := s.filter (fun i : Fin n => ¬ i < j)
  have ht : t = Finset.Iio j := by
    ext i
    simp [t,s]
    intro h
    have hj := j.isLt
    have hi : i.val < j.val := h
    omega
  have hn : 0 < n := by have := j.isLt; omega
  let last : Fin n := ⟨n-1, by omega⟩
  have hs : s = Finset.Iio last := by
    ext i
    simp [s,last, Fin.lt_def]
  have hc : u.card = n-1-j.val := by
    have he := Finset.sum_filter_add_sum_filter_not s (fun i : Fin n => i < j) (fun _ => (1:ℕ))
    change (∑ i ∈ t, 1) + (∑ i ∈ u, 1) = ∑ i ∈ s, 1 at he
    simp only [sum_const, nsmul_eq_mul, mul_one] at he
    rw [ht,hs,Fin.card_Iio,Fin.card_Iio] at he
    change j.val + u.card = n-1 at he
    omega
  refine ⟨∏ i ∈ u, x i, ?_, ?_⟩
  · calc
      _ = ∏ _i ∈ u, β^2 := by simp [hc]
      _ ≤ _ := prod_le_prod (fun _ _ => sq_nonneg β) (fun i _ => hx i)
  · have h := Finset.prod_filter_mul_prod_filter_not s (fun i : Fin n => i < j) x
    change (∏ i ∈ t, x i)*(∏ i ∈ u, x i) = ∏ i ∈ s, x i at h
    have hfilter : univ.filter (fun i : Fin n => i < j) = Finset.Iio j := by ext i; simp
    rw [ht] at h
    rw [hfilter]
    exact h.symm

theorem pathJacobian_pivot_ratio {ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → ℝ)
    (e : ι → Fin n → ℕ) (x : Fin n → ℝ) (j : Fin n)
    (A β H : ℝ) (hβ : 0 < β) (hH : 0 < H)
    (hx : ∀ i, β^2 ≤ x i ∧ x i ≤ A^2)
    (hcount : (s.filter (fun w => e w j ≠ 0)).card ≤ (2*n).choose (n-1-j.val))
    (hdeg : ∀ w ∈ s, ∑ i, e w i = n)
    (hpre : ∀ w ∈ s, e w j ≠ 0 → ∀ i, i ≤ j → 1 ≤ e w i)
    (hcross : ∀ w ∈ s, e w j ≤ n-j.val)
    (hcoeff : ∀ w ∈ s, e w j ≠ 0 → |c w| ≤ H*(2*(n-1-j.val:ℕ)+1)) :
    |pathJacobian s c e x j| /
      (H*(∏ i ∈ univ.filter (fun i : Fin n => i.val < n-1), x i)) ≤
      ((n-j.val:ℕ):ℝ)*(2*(n-1-j.val:ℕ)+1)*
        ((2*n).choose (n-1-j.val):ℝ)*(A/β)^(2*(n-1-j.val)) := by
  obtain ⟨Q,hQ,h⟩ := pivot_product_split x j β (fun i => (hx i).1)
  rw [h,← mul_assoc]
  exact pathJacobian_ratio s c e x j A β H Q hβ hH hx hQ hcount hdeg hpre hcross hcoeff

#print axioms pivot_product_split
#print axioms pathJacobian_pivot_ratio

end
end Lanzarini.Originality05C
