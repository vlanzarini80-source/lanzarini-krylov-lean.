import P86_5_DiagonalPerturbationLocality

namespace Lanzarini
noncomputable section

abbrev p86_WZ (N : ℕ) (a b : Fin N → ℝ) (z i : Fin N) :=
  p85_2_z N a b (p86_G_e0 z) i

theorem p86_WZ_entry (N : ℕ) (a b : Fin N → ℝ) (z i : Fin N) (k : ℕ) :
    p86_WZ N a b z i k 0 = (p86_D_gen N a b ^ k) i z := by
  simp only [p86_WZ, p85_2_z, jacobiState_zero, p86_D_gen, Matrix.mulVec,
    dotProduct, p86_G_e0, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem p86_WZ_support (N : ℕ) (a b : Fin N → ℝ) (z i : Fin N)
    (hz : z.val = 0) (k : ℕ) (hk : k < i.val) :
    p86_WZ N a b z i k 0 = 0 := by
  rw [p86_WZ_entry]
  exact p86_2_power_band _ (p86_2_band_entry N a b) k i z (Or.inl (by omega))

theorem p86_WZ_agree (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (ha : ∀ j : Fin N, j.val < m → a j = 0) (z i : Fin N)
    (hz : z.val = 0) (k : ℕ) (hk : k ≤ i.val ∨ k+i.val ≤ 2*m) :
    p86_WZ N a b z i k 0 = p86_WZ N (fun _ => 0) b z i k 0 := by
  rw [p86_WZ_entry, p86_WZ_entry]
  exact p86_D_power_agree _ _ (p86_2_band_entry N a b)
    (p86_2_band_entry N (fun _ => 0) b) m
    (p86_D_gen_agree N a b m ha) z hz k i hk

-- Compare product jets using only terms inside the nonzero support.
theorem p86_W_product_agree (X Y X' Y' : ℕ → ℝ → ℂ)
    (p q k i j : ℕ)
    (hx : ∀ l < p, X l 0 = 0) (hx' : ∀ l < p, X' l 0 = 0)
    (hy : ∀ l < q, Y l 0 = 0) (hy' : ∀ l < q, Y' l 0 = 0)
    (hX : ∀ l, p ≤ l → l ≤ k+i → l+q ≤ k+i+j → X l 0 = X' l 0)
    (hY : ∀ l, q ≤ l → l ≤ k+j → l+p ≤ k+i+j → Y l 0 = Y' l 0) :
    p86_3b_product X Y k i j 0 = p86_3b_product X' Y' k i j 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [p86_3b_product]
    by_cases hi : i < p
    · rw [hx i hi, hx' i hi, zero_mul, zero_mul]
    · by_cases hj : j < q
      · rw [hy j hj, hy' j hj, mul_zero, mul_zero]
      · rw [hX i (by omega) (by omega) (by omega),
          hY j (by omega) (by omega) (by omega)]
  | succ k ih =>
    simp only [p86_3b_product]
    rw [ih (i+1) j (by intro l h1 h2 h3; exact hX l h1 (by omega) (by omega))
        (by intro l h1 h2 h3; exact hY l h1 (by omega) (by omega)),
        ih i (j+1) (by intro l h1 h2 h3; exact hX l h1 (by omega) (by omega))
        (by intro l h1 h2 h3; exact hY l h1 (by omega) (by omega))]

theorem p86_W_pair_agree (X Y X' Y' : ℕ → ℝ → ℂ)
    (p q k i j : ℕ)
    (hx : ∀ l < p, X l 0 = 0) (hx' : ∀ l < p, X' l 0 = 0)
    (hy : ∀ l < q, Y l 0 = 0) (hy' : ∀ l < q, Y' l 0 = 0)
    (hX : ∀ l, p ≤ l → l ≤ k+i → l+q ≤ k+i+j → X l 0 = X' l 0)
    (hY : ∀ l, q ≤ l → l ≤ k+j → l+p ≤ k+i+j → Y l 0 = Y' l 0) :
    p85_2_pairJet X Y k i j 0 = p85_2_pairJet X' Y' k i j 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [p85_2_pairJet]
    by_cases hi : i < p
    · rw [hx i hi, hx' i hi, star_zero, zero_mul, zero_mul]
    · by_cases hj : j < q
      · rw [hy j hj, hy' j hj, mul_zero, mul_zero]
      · rw [hX i (by omega) (by omega) (by omega),
          hY j (by omega) (by omega) (by omega)]
  | succ k ih =>
    simp only [p85_2_pairJet]
    rw [ih (i+1) j (by intro l h1 h2 h3; exact hX l h1 (by omega) (by omega))
        (by intro l h1 h2 h3; exact hY l h1 (by omega) (by omega)),
        ih i (j+1) (by intro l h1 h2 h3; exact hX l h1 (by omega) (by omega))
        (by intro l h1 h2 h3; exact hY l h1 (by omega) (by omega))]

theorem p86_W_K_agree (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (ha : ∀ j : Fin N, j.val < m → a j = 0) (z : Fin N)
    (hz : z.val = 0) (k : ℕ) (hk : k ≤ 2*m) :
    p86_1_K N a b (p86_G_e0 z) k 0 =
      p86_1_K N (fun _ => 0) b (p86_G_e0 z) k 0 := by
  unfold p86_1_K p85_2_momentJet
  apply Finset.sum_congr rfl
  intro i hi
  unfold p85_2_probabilityJet
  congr 2
  apply p86_W_pair_agree _ _ _ _ i.val i.val k 0 0
  · exact p86_WZ_support N a b z i hz
  · exact p86_WZ_support N (fun _ => 0) b z i hz
  · exact p86_WZ_support N a b z i hz
  · exact p86_WZ_support N (fun _ => 0) b z i hz
  · intro l h1 h2 h3
    exact p86_WZ_agree N a b m ha z i hz l (Or.inr (by omega))
  · intro l h1 h2 h3
    exact p86_WZ_agree N a b m ha z i hz l (Or.inr (by omega))

-- Centering transfer follows from the actual probability jets.
theorem p86_W_center_agree (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (ha : ∀ j : Fin N, j.val < m → a j = 0) (z i : Fin N)
    (hz : z.val = 0) (k : ℕ) (hk : k ≤ 2*m) :
    p86_3b_center N a b (p86_G_e0 z) i k 0 =
      p86_3b_center N (fun _ => 0) b (p86_G_e0 z) i k 0 := by
  unfold p86_3b_center
  rw [p86_W_K_agree N a b m ha z hz k hk]

theorem p86_W_product_sub (X Y X' Y' : ℕ → ℝ → ℂ) (k i j : ℕ) :
    p86_3b_product X Y k i j 0 - p86_3b_product X' Y' k i j 0 =
      p86_3b_product (fun l t => X l t - X' l t) Y k i j 0 +
      p86_3b_product X' (fun l t => Y l t - Y' l t) k i j 0 := by
  induction k generalizing i j with
  | zero => simp only [p86_3b_product]; ring
  | succ k ih =>
    simp only [p86_3b_product]
    rw [show p86_3b_product X Y k (i+1) j 0 + p86_3b_product X Y k i (j+1) 0 -
      (p86_3b_product X' Y' k (i+1) j 0 + p86_3b_product X' Y' k i (j+1) 0) =
      (p86_3b_product X Y k (i+1) j 0 - p86_3b_product X' Y' k (i+1) j 0) +
      (p86_3b_product X Y k i (j+1) 0 - p86_3b_product X' Y' k i (j+1) 0) by ring,
      ih, ih]
    ring

-- The raw critical coefficient of the difference of two products:
-- the binomial factors are obtained from the certified Leibniz rule.
theorem p86_W_critical_algebra (X Y DX DY : ℕ → ℝ → ℂ) (m : ℕ)
    (hm : 1 ≤ m)
    (hx : ∀ l < 1, X l 0 = 0)
    (hy : ∀ l < m, Y l 0 = 0)
    (hdx : ∀ l < 2*m, DX l 0 = 0)
    (hdy : ∀ l < m+1, DY l 0 = 0)
    (hm3 : 3 ≤ m) :
    p86_3b_product X (fun l => DY (l+1)) (m+1) 0 0 0 -
      p86_3b_product DY (fun l => X (l+1)) (m+1) 0 0 0 * (m : ℂ) =
      X 1 0 * DY (m+1) 0 := by
  have h1 := p86_3i_product_leading X (fun l => DY (l+1)) 1 m (m+1) 0 0 hx
    (fun l hl => hdy (l+1) (by omega)) (by omega) (by omega) (by omega)
  have h2 := p86_3i_product_leading DY (fun l => X (l+1)) (m+1) 0 (m+1) 0 0 hdy
    (by intro l hl; omega) (by omega) (by omega) (by omega)
  rw [h1, h2]
  simp
  <;> push_cast <;> ring

#print axioms p86_WZ_entry
#print axioms p86_WZ_support
#print axioms p86_WZ_agree
#print axioms p86_W_product_agree
#print axioms p86_W_pair_agree
#print axioms p86_W_K_agree
#print axioms p86_W_center_agree
#print axioms p86_W_product_sub
#print axioms p86_W_critical_algebra

end
end Lanzarini
