import P86_3h_PhysicalCenteringJets

namespace Lanzarini

theorem p86_3i_product_leading (X Y : ℕ → ℝ → ℂ)
    (a b k i j : ℕ)
    (hX : ∀ l < a, X l 0 = 0)
    (hY : ∀ l < b, Y l 0 = 0)
    (hi : i ≤ a) (hj : j ≤ b) (hk : k+i+j = a+b) :
    p86_3b_product X Y k i j 0 =
      (Nat.choose k (a-i) : ℂ) * X a 0 * Y b 0 := by
  induction k generalizing i j with
  | zero =>
    have e₁ : i = a := by omega
    have e₂ : j = b := by omega
    subst i
    subst j
    simp [p86_3b_product]
  | succ k ih =>
    simp only [p86_3b_product]
    by_cases ei : i = a
    · subst i
      have hz : p86_3b_product X Y k (a+1) j 0 = 0 := by
        have haux : ∀ k i j : ℕ, k+j < b →
            p86_3b_product X Y k i j 0 = 0 := by
          intro k
          induction k with
          | zero =>
            intro i j h
            simp [p86_3b_product, hY j (by omega)]
          | succ k ih =>
            intro i j h
            simp only [p86_3b_product]
            rw [ih (i+1) j (by omega), ih i (j+1) (by omega), add_zero]
        exact haux k (a+1) j (by omega)
      rw [hz, zero_add, ih a (j+1) (by omega) (by omega) (by omega)]
      simp
    · by_cases ej : j = b
      · subst j
        have hz : p86_3b_product X Y k i (b+1) 0 = 0 := by
          have haux : ∀ k i j : ℕ, k+i < a →
              p86_3b_product X Y k i j 0 = 0 := by
            intro k
            induction k with
            | zero =>
              intro i j h
              simp [p86_3b_product, hX i (by omega)]
            | succ k ih =>
              intro i j h
              simp only [p86_3b_product]
              rw [ih (i+1) j (by omega), ih i (j+1) (by omega), add_zero]
          exact haux k i (b+1) (by omega)
        rw [hz, add_zero, ih (i+1) b (by omega) (by omega) (by omega)]
        have e₁ : a-(i+1) = k := by omega
        have e₂ : a-i = k+1 := by omega
        simp [e₁, e₂]
      · rw [ih (i+1) j (by omega) hj (by omega),
            ih i (j+1) hi (by omega) (by omega)]
        have e : a-i = (a-(i+1))+1 := by omega
        rw [e, Nat.choose_succ_succ]
        push_cast
        ring

#print axioms p86_3i_product_leading

end Lanzarini
