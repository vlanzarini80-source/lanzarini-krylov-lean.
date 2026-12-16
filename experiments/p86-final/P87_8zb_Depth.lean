import P87_8za_PhysicalScalarCoefficients
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

theorem p878zb_band (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z i : Fin N) (hz : z.val=0) (k : ℕ) (hk : k < i.val) : (A^k) i z = 0 := by
  rw [p878y_matrix_power_walk_expansion]
  apply Finset.sum_eq_zero
  intro w _
  by_contra hn
  exact (not_le_of_gt hk) (p878za_pathTerm_endpoint_le A hA z i hz k w hn)

theorem p878zb_agree (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hB : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → B i j = 0)
    (m : ℕ) (hAB : ∀ i j, i ≠ j ∨ i.val < m → A i j = B i j)
    (z i : Fin N) (hz : z.val=0) (k : ℕ) (hk : k+i.val ≤ 2*m) :
    (A^k) i z = (B^k) i z := by
  rw [p878y_matrix_power_walk_expansion,p878y_matrix_power_walk_expansion]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : ∃ q < k, m ≤ (p878y_pathVertices i w q).val ∧
      p878y_pathVertices i w q = p878y_pathVertices i w (q+1)
  · obtain ⟨q,hq,hl,he⟩ := h
    have hu (D : Matrix (Fin N) (Fin N) ℂ)
        (hd : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → D i j = 0) :
        p878y_pathTerm D z k i w = 0 := by
      by_contra hn
      have := p878y_matrix_power_term_distance D hd z i hz k q _ w hn hq rfl
        (congrArg Fin.val he.symm)
      omega
    rw [hu A hA,hu B hB]
  · exact p878za_pathTerm_congr_tail A B m hAB z i k w h

def p878zb_T (A : Matrix (Fin N) (Fin N) ℂ) (z i j : Fin N) (k l : ℕ) :=
  star ((A^k) i z) * A i j * ((A^l) j z)

def p878zb_weight (k l : ℕ) := if k=l then 2*k else 2*min k l+1

theorem p878zb_support (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hB : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → B i j = 0)
    (m : ℕ) (hAB : ∀ i j, i ≠ j ∨ i.val < m → A i j = B i j)
    (z i j : Fin N) (hz : z.val=0) (k l : ℕ) (hkl : k+l=2*m)
    (hne : p878zb_T A z i j k l ≠ p878zb_T B z i j k l) :
    i.val+j.val = p878zb_weight k l := by
  have hi : i.val ≤ k := by
    by_contra! h
    exact hne (by simp [p878zb_T,p878zb_band A hA z i hz k h,p878zb_band B hB z i hz k h])
  have hj : j.val ≤ l := by
    by_contra! h
    exact hne (by simp [p878zb_T,p878zb_band A hA z j hz l h,p878zb_band B hB z j hz l h])
  have hb : ¬ (i.val > j.val+1 ∨ j.val > i.val+1) := by
    intro h
    exact hne (by simp [p878zb_T,hA i j h,hB i j h])
  unfold p878zb_weight
  split <;> by_contra hh <;> apply hne <;> unfold p878zb_T <;>
    rw [p878zb_agree A B hA hB m hAB z i hz k (by omega),
        p878zb_agree A B hA hB m hAB z j hz l (by omega),
        hAB i j (by by_cases h : i=j; · subst j; right; omega
                    exact Or.inl h)]
#print axioms p878zb_band
#print axioms p878zb_agree
#print axioms p878zb_support
end
end Lanzarini
namespace Lanzarini
noncomputable section
variable {N : ℕ}
theorem p878zb_total (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.conjTranspose=A) (z : Fin N) (k l : ℕ) :
    (∑ i, ∑ j, p878zb_T A z i j k l) = (A^(k+l+1)) z z := by
  rw [show k+l+1=k+(1+l) by omega,pow_add,pow_add,pow_one,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he : star ((A^k) i z) = (A^k) z i := by
    change (A^k).conjTranspose z i = _
    rw [Matrix.conjTranspose_pow,hA]
  simp only [p878zb_T,he,Matrix.mul_apply,Finset.mul_sum,mul_assoc]

theorem p878zb_central (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hB : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → B i j = 0)
    (hsa : A.conjTranspose=A) (hsb : B.conjTranspose=B)
    (m : ℕ) (hAB : ∀ i j, i ≠ j ∨ i.val < m → A i j = B i j)
    (z d : Fin N) (hz : z.val=0) (hd : d.val=m) :
    (A^(2*m+1)) z z - (B^(2*m+1)) z z =
      star ((B^m) d z)*(A d d - B d d)*((B^m) d z) := by
  have he (i : Fin N) : (A^m) i z = (B^m) i z := by
    by_cases h : m < i.val
    · rw [p878zb_band A hA z i hz m h,p878zb_band B hB z i hz m h]
    exact p878zb_agree A B hA hB m hAB z i hz m (by omega)
  rw [two_mul,←p878zb_total A hsa z m m,←p878zb_total B hsb z m m,←Finset.sum_sub_distrib]
  simp_rw [←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single d]
    · simp only [p878zb_T,he]; ring
    · intro j _ hj
      simp only [p878zb_T,he,hAB d j (Or.inl (Ne.symm hj)),sub_self]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : m < i.val
    · simp [p878zb_T,he,p878zb_band B hB z i hz m h]
    have hl : i.val < m := by omega
    simp only [p878zb_T,he,hAB i j (Or.inr hl),sub_self]
  · simp
#print axioms p878zb_total
#print axioms p878zb_central
end
end Lanzarini
