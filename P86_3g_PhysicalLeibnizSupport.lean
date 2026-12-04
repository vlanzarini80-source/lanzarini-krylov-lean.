import P86_3f_PhysicalCoefficientTransfer

namespace Lanzarini

theorem p86_3g_product_zero (X Y : ℕ → ℝ → ℂ)
    (a b k i j : ℕ)
    (hX : ∀ l < a, X l 0 = 0)
    (hY : ∀ l < b, Y l 0 = 0)
    (h : k+i+j < a+b) :
    p86_3b_product X Y k i j 0 = 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [p86_3b_product]
    by_cases hi : i < a
    · rw [hX i hi, zero_mul]
    · rw [hY j (by omega), mul_zero]
  | succ k ih =>
    simp only [p86_3b_product]
    rw [ih (i+1) j (by omega), ih i (j+1) (by omega), add_zero]

theorem p86_3g_product_parity (X Y : ℕ → ℝ → ℂ)
    (a b k i j : ℕ)
    (hX : ∀ l, l % 2 ≠ a % 2 → X l 0 = 0)
    (hY : ∀ l, l % 2 ≠ b % 2 → Y l 0 = 0)
    (h : (k+i+j) % 2 ≠ (a+b) % 2) :
    p86_3b_product X Y k i j 0 = 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [p86_3b_product]
    by_cases hi : i % 2 ≠ a % 2
    · rw [hX i hi, zero_mul]
    · rw [hY j (by omega), mul_zero]
  | succ k ih =>
    simp only [p86_3b_product]
    rw [ih (i+1) j (by omega), ih i (j+1) (by omega), add_zero]

theorem p86_3g_state_tower (N : ℕ) (b : Fin N → ℝ)
    (i : Fin N) (k : ℕ) :
    p85_2_z N (fun _ => 0) b (fun j => if j.val = 0 then 1 else 0) i k 0 =
      p86_3d_jet N b k i := by
  unfold p86_3d_jet
  rw [p85_1_component_iteratedDeriv]
  rfl

theorem p86_3g_state_zero (N : ℕ) (b : Fin N → ℝ)
    (i : Fin N) (k : ℕ) (h : k < i.val) :
    p85_2_z N (fun _ => 0) b (fun j => if j.val = 0 then 1 else 0) i k 0 = 0 := by
  rw [p86_3g_state_tower, p86_3d_phase_bridge, p86_3c_walk_locality _ _ _ h]
  simp

theorem p86_3g_state_parity (N : ℕ) (b : Fin N → ℝ)
    (i : Fin N) (k : ℕ) (h : k % 2 ≠ i.val % 2) :
    p85_2_z N (fun _ => 0) b (fun j => if j.val = 0 then 1 else 0) i k 0 = 0 := by
  rw [p86_3g_state_tower, p86_3d_phase_bridge, p86_3c_walk_parity _ _ _ h]
  simp

#print axioms p86_3g_product_zero
#print axioms p86_3g_product_parity
#print axioms p86_3g_state_tower
#print axioms p86_3g_state_zero
#print axioms p86_3g_state_parity

end Lanzarini
