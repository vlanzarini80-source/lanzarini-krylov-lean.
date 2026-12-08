import P86_4_GramPhysicalBridge

namespace Lanzarini
noncomputable section

-- General diagonal perturbation supported at sites at least m.
-- The two alternatives give the sharp walk-length threshold
-- k < m + 1 + |m-i| on either side of the first possible defect.
theorem p86_D_power_agree {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hB : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → B i j = 0)
    (m : ℕ) (hAB : ∀ i j, i ≠ j ∨ i.val < m → A i j = B i j)
    (z : Fin N) (hz : z.val = 0) (k : ℕ) (i : Fin N)
    (hk : k ≤ i.val ∨ k+i.val ≤ 2*m) :
    (A^k) i z = (B^k) i z := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hband : i.val > l.val+1 ∨ l.val > i.val+1
    · rw [hA i l hband, hB i l hband, zero_mul, zero_mul]
    · by_cases he : i ≠ l ∨ i.val < m
      · rw [hAB i l he, ih l (by omega)]
      · have hil : i = l := by
          by_contra hn
          exact he (Or.inl hn)
        have hmi : m ≤ i.val := by
          by_contra hn
          exact he (Or.inr (by omega))
        subst l
        have hki : i.val > z.val+k := by omega
        rw [p86_2_power_band A hA k i z (Or.inl hki),
          p86_2_power_band B hB k i z (Or.inl hki), mul_zero, mul_zero]

-- First possible changed jet at the first perturbed site:
-- only the diagonal stay at that site can contribute.
theorem p86_D_first_stay {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hB : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → B i j = 0)
    (m : ℕ) (hAB : ∀ i j, i ≠ j ∨ i.val < m → A i j = B i j)
    (z : Fin N) (hz : z.val = 0) (i : Fin N) (hi : i.val = m) :
    (A^(m+1)) i z - (B^(m+1)) i z =
      (A i i - B i i) * (B^m) i z := by
  rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [p86_D_power_agree A B hA hB m hAB z hz m i (Or.inl (by omega))]
    ring
  · intro l hl hli
    by_cases hband : i.val > l.val+1 ∨ l.val > i.val+1
    · rw [hA i l hband, hB i l hband]
      ring
    · rw [hAB i l (Or.inl (Ne.symm hli)),
        p86_D_power_agree A B hA hB m hAB z hz m l (by omega)]
      ring
  · simp

def p86_D_gen (N : ℕ) (a b : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ := (-Complex.I) • jacobiComplex N a b

theorem p86_D_gen_agree (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (ha : ∀ j : Fin N, j.val < m → a j = 0) (i j : Fin N)
    (h : i ≠ j ∨ i.val < m) :
    p86_D_gen N a b i j = p86_D_gen N (fun _ => 0) b i j := by
  rcases h with hn | hl
  · simp [p86_D_gen, jacobiComplex, jacobiReal, jacobiRealEntry, hn]
  · by_cases hn : i = j
    · subst j
      simp [p86_D_gen, jacobiComplex, jacobiReal, jacobiRealEntry, ha i hl]
    · simp [p86_D_gen, jacobiComplex, jacobiReal, jacobiRealEntry, hn]

theorem p86_D_jet_entry (N : ℕ) (a b : Fin N → ℝ) (z i : Fin N) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => jacobiState N a b t (p86_G_e0 z) i) 0 =
      (p86_D_gen N a b ^ k) i z := by
  rw [p85_1_component_initial_jet]
  simp only [p86_D_gen, Matrix.mulVec, dotProduct, p86_G_e0, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem p86_D_physical_jet_agree (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i : Fin N) (hz : z.val = 0) (k : ℕ)
    (hk : k ≤ i.val ∨ k+i.val ≤ 2*m) :
    iteratedDeriv k (fun t : ℝ => jacobiState N a b t (p86_G_e0 z) i) 0 =
      iteratedDeriv k (fun t : ℝ => jacobiState N (fun _ => 0) b t (p86_G_e0 z) i) 0 := by
  rw [p86_D_jet_entry, p86_D_jet_entry]
  exact p86_D_power_agree _ _ (p86_2_band_entry N a b)
    (p86_2_band_entry N (fun _ => 0) b) m
    (p86_D_gen_agree N a b m ha) z hz k i hk

-- The leading changed physical jet, including phase, is derived from
-- the single diagonal stay and the previously checked first-path identity.
theorem p86_D_physical_first_stay (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i : Fin N) (hz : z.val = 0) (hi : i.val = m) :
    iteratedDeriv (m+1) (fun t : ℝ => jacobiState N a b t (p86_G_e0 z) i) 0 -
      iteratedDeriv (m+1) (fun t : ℝ => jacobiState N (fun _ => 0) b t (p86_G_e0 z) i) 0 =
      (-Complex.I)^(m+1) * (a i : ℂ) * ∏ l : Fin i.val, (b ⟨l.val, by omega⟩ : ℂ) := by
  rw [p86_D_jet_entry, p86_D_jet_entry]
  rw [p86_D_first_stay (p86_D_gen N a b) (p86_D_gen N (fun _ => 0) b)
    (p86_2_band_entry N a b) (p86_2_band_entry N (fun _ => 0) b)
    m (p86_D_gen_agree N a b m ha) z hz i hi]
  have hfirst : (p86_D_gen N (fun _ => 0) b ^ m) i z =
      (-Complex.I)^m * ∏ l : Fin i.val, (b ⟨l.val, by omega⟩ : ℂ) := by
    subst m
    rw [← p86_D_jet_entry]
    exact p86_2_initial_jet_first N (fun _ => 0) b z i hz
  rw [hfirst]
  simp [p86_D_gen, jacobiComplex, jacobiReal, jacobiRealEntry, pow_succ]
  <;> ring

#print axioms p86_D_power_agree
#print axioms p86_D_first_stay
#print axioms p86_D_gen_agree
#print axioms p86_D_jet_entry
#print axioms p86_D_physical_jet_agree
#print axioms p86_D_physical_first_stay

end
end Lanzarini
