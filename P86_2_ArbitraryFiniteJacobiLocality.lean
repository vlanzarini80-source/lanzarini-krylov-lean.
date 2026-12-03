import P85_1_GeneralPhysicalJetClosure

namespace Lanzarini

theorem p86_2_band_entry (n : ℕ) (a b : Fin n → ℝ) (i j : Fin n)
    (h : i.val > j.val + 1 ∨ j.val > i.val + 1) :
    (((-Complex.I) • jacobiComplex n a b) : Matrix (Fin n) (Fin n) ℂ) i j = 0 := by
  have hn : i ≠ j := by intro he; subst j; omega
  have h1 : i.val + 1 ≠ j.val := by omega
  have h2 : j.val + 1 ≠ i.val := by omega
  simp [jacobiComplex, jacobiReal, jacobiRealEntry, hn, h1, h2]

theorem p86_2_power_band {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (k : ℕ) (i j : Fin N)
    (h : i.val > j.val+k ∨ j.val > i.val+k) :
    (A^k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    have hn : i ≠ j := by intro he; subst j; omega
    simp [Matrix.one_apply, hn]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l hl
    by_cases hb : l.val > j.val+1 ∨ j.val > l.val+1
    · rw [hA l j hb, mul_zero]
    · rw [ih i l (by omega), zero_mul]

theorem p86_2_jacobi_power_locality (N : ℕ) (a b : Fin N → ℝ)
    (k : ℕ) (i j : Fin N)
    (h : i.val > j.val+k ∨ j.val > i.val+k) :
    (jacobiComplex N a b ^ k) i j = 0 := by
  apply p86_2_power_band _ _ k i j h
  intro u v huv
  have hn : u ≠ v := by intro he; subst v; omega
  have h1 : u.val+1 ≠ v.val := by omega
  have h2 : v.val+1 ≠ u.val := by omega
  simp [jacobiComplex, jacobiReal, jacobiRealEntry, hn, h1, h2]

theorem p86_2_first_path {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (z : Fin N) (hz : z.val = 0) (k : ℕ) (i : Fin N)
    (hi : i.val = k) :
    (A^k) i z = ∏ l : Fin k,
      A ⟨l.val+1, by omega⟩ ⟨l.val, by omega⟩ := by
  induction k generalizing i with
  | zero =>
    have he : i = z := Fin.ext (by omega)
    subst i
    simp
  | succ k ih =>
    let j : Fin N := ⟨k, by omega⟩
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [ih j rfl, Fin.prod_univ_castSucc]
      have he : (⟨k+1, by omega⟩ : Fin N) = i := Fin.ext hi.symm
      change A i j * (∏ l : Fin k, A ⟨l.val+1, by omega⟩ ⟨l.val, by omega⟩) =
        (∏ l : Fin k, A ⟨l.val+1, by omega⟩ ⟨l.val, by omega⟩) * A ⟨k+1, by omega⟩ j
      rw [he, mul_comm]
    · intro l hl hne
      by_cases hlt : l.val < k
      · rw [hA i l (Or.inl (by omega)), zero_mul]
      · have hgt : l.val > k := by
          have hh : l.val ≠ k := by
            intro he
            exact hne (Fin.ext he)
          omega
        rw [p86_2_power_band A hA k l z (Or.inl (by omega)), mul_zero]
    · simp

theorem p86_2_initial_jet_zero (N : ℕ) (a b : Fin N → ℝ)
    (z i : Fin N) (hz : z.val = 0) (k : ℕ) (hk : k < i.val) :
    iteratedDeriv k (fun t : ℝ => jacobiState N a b t
      (fun j => if j = z then 1 else 0) i) 0 = 0 := by
  rw [p85_1_component_initial_jet]
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact p86_2_power_band _ (p86_2_band_entry N a b) k i z (Or.inl (by omega))

theorem p86_2_initial_jet_first (N : ℕ) (a b : Fin N → ℝ)
    (z i : Fin N) (hz : z.val = 0) :
    iteratedDeriv i.val (fun t : ℝ => jacobiState N a b t
      (fun j => if j = z then 1 else 0) i) 0 =
      (-Complex.I)^i.val * ∏ l : Fin i.val, (b ⟨l.val, by omega⟩ : ℂ) := by
  rw [p85_1_component_initial_jet]
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [p86_2_first_path _ (p86_2_band_entry N a b) z hz i.val i rfl]
  have hentry (l : Fin i.val) :
      (((-Complex.I) • jacobiComplex N a b) : Matrix (Fin N) (Fin N) ℂ)
        ⟨l.val+1, by omega⟩ ⟨l.val, by omega⟩ =
      (-Complex.I) * (b ⟨l.val, by omega⟩ : ℂ) := by
    have hn : (⟨l.val+1, by omega⟩ : Fin N) ≠ ⟨l.val, by omega⟩ := by
      intro he
      have hh := congrArg Fin.val he
      simp at hh
    have hback : l.val + 1 + 1 ≠ l.val := by omega
    simp [jacobiComplex, jacobiReal, jacobiRealEntry, hn, hback]
  simp_rw [hentry]
  rw [Finset.prod_mul_distrib]
  simp

#print axioms p86_2_band_entry
#print axioms p86_2_power_band
#print axioms p86_2_jacobi_power_locality
#print axioms p86_2_first_path
#print axioms p86_2_initial_jet_zero
#print axioms p86_2_initial_jet_first

end Lanzarini
