import P87_8zb_Depth
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

def p878zd_Banded (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0

def p878zd_Prefix (A B : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) : Prop :=
  ∀ i j, i.val < m → j.val < m → A i j = B i j

-- A difference outside the m-site prefix cannot travel from 0 to i
-- in fewer than 2m-i factors. Valid for changes of edges as well as diagonals.
theorem p878zd_prefix_power (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : p878zd_Banded A) (hB : p878zd_Banded B)
    (m : ℕ) (hAB : p878zd_Prefix A B m)
    (z : Fin N) (hz : z.val=0) (k : ℕ) (i : Fin N) (hk : k+i.val < 2*m) :
    (A^k) i z = (B^k) i z := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    by_cases h : k+1 < i.val
    · rw [p878zb_band A hA z i hz _ h,p878zb_band B hB z i hz _ h]
    have hi : i.val < m := by omega
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hn : i.val > j.val+1 ∨ j.val > i.val+1
    · rw [hA i j hn,hB i j hn,zero_mul,zero_mul]
    by_cases hj : j.val < m
    · rw [hAB i j hi hj,ih j (by omega)]
    · have hkj : k<j.val := by omega
      rw [p878zb_band A hA z j hz _ hkj,p878zb_band B hB z j hz _ hkj,mul_zero,mul_zero]

def p878zd_U (A : Matrix (Fin N) (Fin N) ℂ) (z i : Fin N) (k l : ℕ) :=
  star ((A^k) i z) * ((A^l) i z)

theorem p878zd_U_below (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : p878zd_Banded A) (hB : p878zd_Banded B)
    (m : ℕ) (hAB : p878zd_Prefix A B m)
    (z i : Fin N) (hz : z.val=0) (k l : ℕ) (hkl : k+l < 2*m) :
    p878zd_U A z i k l = p878zd_U B z i k l := by
  by_cases hk : k < i.val
  · simp [p878zd_U,p878zb_band A hA z i hz k hk,p878zb_band B hB z i hz k hk]
  by_cases hl : l < i.val
  · simp [p878zd_U,p878zb_band A hA z i hz l hl,p878zb_band B hB z i hz l hl]
  simp only [p878zd_U,p878zd_prefix_power A B hA hB m hAB z hz k i (by omega),
    p878zd_prefix_power A B hA hB m hAB z hz l i (by omega)]

theorem p878zd_U_support (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : p878zd_Banded A) (hB : p878zd_Banded B)
    (m : ℕ) (hAB : p878zd_Prefix A B m)
    (z i : Fin N) (hz : z.val=0) (k l : ℕ) (hkl : k+l = 2*m)
    (hne : p878zd_U A z i k l ≠ p878zd_U B z i k l) :
    i.val = min k l := by
  by_cases hk : k < i.val
  · exact False.elim (hne (by simp [p878zd_U,p878zb_band A hA z i hz k hk,p878zb_band B hB z i hz k hk]))
  by_cases hl : l < i.val
  · exact False.elim (hne (by simp [p878zd_U,p878zb_band A hA z i hz l hl,p878zb_band B hB z i hz l hl]))
  by_contra hn
  apply hne
  simp only [p878zd_U,p878zd_prefix_power A B hA hB m hAB z hz k i (by omega),
    p878zd_prefix_power A B hA hB m hAB z hz l i (by omega)]

theorem p878zd_U_total (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.conjTranspose=A) (z : Fin N) (k l : ℕ) :
    (∑ i, p878zd_U A z i k l) = (A^(k+l)) z z := by
  rw [pow_add,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he : star ((A^k) i z) = (A^k) z i := by
    change (A^k).conjTranspose z i = _
    rw [Matrix.conjTranspose_pow,hA]
  simp [p878zd_U,he]

theorem p878zd_U_central (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : p878zd_Banded A) (hB : p878zd_Banded B)
    (hsa : A.conjTranspose=A) (hsb : B.conjTranspose=B)
    (m : ℕ) (hAB : p878zd_Prefix A B m)
    (z d : Fin N) (hz : z.val=0) (hd : d.val=m) :
    (A^(2*m)) z z - (B^(2*m)) z z =
      p878zd_U A z d m m - p878zd_U B z d m m := by
  rw [two_mul,←p878zd_U_total A hsa z m m,←p878zd_U_total B hsb z m m,←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single d]
  · intro i _ hi
    have he : p878zd_U A z i m m = p878zd_U B z i m m := by
      by_contra hn
      have := p878zd_U_support A B hA hB m hAB z i hz m m (by omega) hn
      exact hi (Fin.ext (by simpa [hd] using this))
    rw [he,sub_self]
  · simp

-- Generic cut weight reduces to the (unique) depth at which its
-- difference is supported, without choosing an expected walk product.
theorem p878zd_U_cut (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : p878zd_Banded A) (hB : p878zd_Banded B)
    (hsa : A.conjTranspose=A) (hsb : B.conjTranspose=B)
    (m : ℕ) (hAB : p878zd_Prefix A B m)
    (z d : Fin N) (hz : z.val=0) (hd : d.val=m) (k l : ℕ) (hkl : k+l=2*m)
    (w : ℂ) :
    (∑ i, (i.val:ℂ)*w*(p878zd_U A z i k l-p878zd_U B z i k l)) =
      ((min k l : ℕ):ℂ)*w*(p878zd_U A z d m m-p878zd_U B z d m m) := by
  rw [←p878zd_U_central A B hA hB hsa hsb m hAB z d hz hd,←hkl,
      ←p878zd_U_total A hsa z k l,←p878zd_U_total B hsb z k l,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : p878zd_U A z i k l = p878zd_U B z i k l
  · simp [he]
  rw [p878zd_U_support A B hA hB m hAB z i hz k l hkl he]

#print axioms p878zd_prefix_power
#print axioms p878zd_U_below
#print axioms p878zd_U_support
#print axioms p878zd_U_total
#print axioms p878zd_U_central
#print axioms p878zd_U_cut
end
end Lanzarini
