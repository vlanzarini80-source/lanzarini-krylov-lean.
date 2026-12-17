import P87_8zr_FiniteCoeff
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem p878zr_jacobi_agree {N : ℕ} (a c b : Fin N → ℝ) (m : ℕ)
    (ha : ∀ i, i.val < m → a i=c i) (i j : Fin N)
    (h : i ≠ j ∨ i.val < m) : p878zr_jacobi a b i j=p878zr_jacobi c b i j := by
  by_cases he : i=j
  · subst j
    have hm : i.val < m := h.resolve_left (by simp)
    simp [p878zr_jacobi,ha i hm]
  · simp [p878zr_jacobi,he]

-- Stronger than common-prefix locality: a changed diagonal requires
-- a diagonal step in addition to the mandatory travel.
theorem p878zr_diag_power_local {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j : Fin N, i.val>j.val+1 ∨ j.val>i.val+1 → A i j=0)
    (hB : ∀ i j : Fin N, i.val>j.val+1 ∨ j.val>i.val+1 → B i j=0)
    (m : ℕ) (hAB : ∀ i j : Fin N, i≠j ∨ i.val < m → A i j=B i j)
    (z : Fin N) (hz : z.val=0) (k : ℕ) (i : Fin N) (hk : k+i.val ≤ 2*m) :
    (A^k) i z=(B^k) i z := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' A,pow_succ' B,Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hn : i.val>j.val+1 ∨ j.val>i.val+1
    · rw [hA i j hn,hB i j hn,zero_mul,zero_mul]
    by_cases hj : k < j.val
    · rw [p878zr_band_power A hA z hz k j hj,p878zr_band_power B hB z hz k j hj,mul_zero,mul_zero]
    have hEq : A i j=B i j := by
      apply hAB
      by_cases he : i=j
      · right
        subst j
        omega
      · exact Or.inl he
    rw [hEq,ih j (by omega)]

theorem p878zr_K_local {N : ℕ} (a c b : Fin N → ℝ) (m r : ℕ)
    (ha : ∀ i, i.val < m → a i=c i) (z : Fin N) (hz : z.val=0)
    (hr : r ≤ 2*m) : p878zr_Kcoeff N a b z r=p878zr_Kcoeff N c b z r := by
  unfold p878zr_Kcoeff
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
  apply Finset.sum_congr rfl
  intro i _
  unfold p878zr_U
  by_cases hi : k < i.val
  · rw [p878zr_band_power _ (p878zr_jacobi_band a b) z hz k i hi,
        p878zr_band_power _ (p878zr_jacobi_band c b) z hz k i hi]
    simp
  by_cases hj : r-k < i.val
  · rw [p878zr_band_power _ (p878zr_jacobi_band a b) z hz (r-k) i hj,
        p878zr_band_power _ (p878zr_jacobi_band c b) z hz (r-k) i hj]
    simp
  rw [p878zr_diag_power_local _ _ (p878zr_jacobi_band a b) (p878zr_jacobi_band c b) m
       (p878zr_jacobi_agree a c b m ha) z hz k i (by omega),
      p878zr_diag_power_local _ _ (p878zr_jacobi_band a b) (p878zr_jacobi_band c b) m
       (p878zr_jacobi_agree a c b m ha) z hz (r-k) i (by omega)]

theorem p878zr_Q_local {N : ℕ} (a c b : Fin N → ℝ) (m r : ℕ)
    (ha : ∀ i, i.val < m → a i=c i) (z : Fin N) (hz : z.val=0)
    (hr : r < 2*m) : p878zr_Qcoeff N a b z r=p878zr_Qcoeff N c b z r := by
  unfold p878zr_Qcoeff
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hn : i.val>j.val+1 ∨ j.val>i.val+1
  · rw [p878zr_jacobi_band a b i j hn,p878zr_jacobi_band c b i j hn]
    simp
  by_cases hi : k < i.val
  · rw [p878zr_band_power _ (p878zr_jacobi_band a b) z hz k i hi,
        p878zr_band_power _ (p878zr_jacobi_band c b) z hz k i hi]
    simp
  by_cases hj : r-k < j.val
  · rw [p878zr_band_power _ (p878zr_jacobi_band a b) z hz (r-k) j hj,
        p878zr_band_power _ (p878zr_jacobi_band c b) z hz (r-k) j hj]
    simp
  have he : i≠j ∨ i.val < m := by
    by_cases h : i=j
    · right; subst j; omega
    · exact Or.inl h
  rw [p878zr_jacobi_agree a c b m ha i j he,
      p878zr_diag_power_local _ _ (p878zr_jacobi_band a b) (p878zr_jacobi_band c b) m
       (p878zr_jacobi_agree a c b m ha) z hz k i (by omega),
      p878zr_diag_power_local _ _ (p878zr_jacobi_band a b) (p878zr_jacobi_band c b) m
       (p878zr_jacobi_agree a c b m ha) z hz (r-k) j (by omega)]

#print axioms p878zr_diag_power_local
#print axioms p878zr_K_local
#print axioms p878zr_Q_local
end
end Lanzarini
