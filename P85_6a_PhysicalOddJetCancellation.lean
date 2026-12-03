import P85_4opt3e_RealPhysicalDeficitJets

namespace Lanzarini

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

-- Only the odd jets needed for the fourth and tenth order Taylor bounds.
theorem p85_6a_phase_odd (k l : ℕ) (hk : k ≤ 9)
    (ho : k % 2 = 1) (hl : l ≤ k) :
    p85_opt3c_phase l (k-l) = 0 := by
  interval_cases k <;> norm_num at ho <;>
    interval_cases l <;>
    norm_num [p85_opt3c_phase, pow_succ, Complex.I_mul_I,
      Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]

theorem p85_6a_probability_odd (p q r d e f : ℝ) (j : Fin 4)
    (k : ℕ) (hk : k ≤ 9) (ho : k % 2 = 1) :
    p85_opt3c_probability p q r d e f j k = 0 := by
  unfold p85_opt3c_probability
  apply Finset.sum_eq_zero
  intro l hl
  have hle : l ≤ k := by
    have hh := Finset.mem_range.mp hl
    omega
  rw [p85_6a_phase_odd k l hk ho hle]
  ring

theorem p85_6a_moment_odd (p q r d e f : ℝ) (w : Fin 4 → ℝ)
    (k : ℕ) (hk : k ≤ 9) (ho : k % 2 = 1) :
    p85_opt3d_moment p q r d e f w k = 0 := by
  unfold p85_opt3d_moment
  apply Finset.sum_eq_zero
  intro j hj
  rw [p85_6a_probability_odd p q r d e f j k hk ho]
  ring

theorem p85_6a_K_odd (p q r d e f : ℝ) (k : ℕ)
    (hk : k ≤ 9) (ho : k % 2 = 1) :
    p85_opt3d_K p q r d e f k = 0 :=
  p85_6a_moment_odd p q r d e f _ k hk ho

theorem p85_6a_M2_odd (p q r d e f : ℝ) (k : ℕ)
    (hk : k ≤ 9) (ho : k % 2 = 1) :
    p85_opt3d_M2 p q r d e f k = 0 :=
  p85_6a_moment_odd p q r d e f _ k hk ho

theorem p85_6a_pair_odd (X Y : ℕ → ℝ) (k i j : ℕ)
    (hX : ∀ m ≤ 10, m % 2 = 1 → X m = 0)
    (hY : ∀ m ≤ 10, m % 2 = 1 → Y m = 0)
    (hb : k+i+j ≤ 10) (ho : (k+i+j) % 2 = 1) :
    p85_opt3e_pair X Y k i j = 0 := by
  induction k generalizing i j with
  | zero =>
    rw [p85_opt3e_pair]
    by_cases hi : i % 2 = 1
    · rw [hX i (by omega) hi, zero_mul]
    · rw [hY j (by omega) (by omega), mul_zero]
  | succ k ih =>
    rw [p85_opt3e_pair, ih (i+1) j (by omega) (by omega),
      ih i (j+1) (by omega) (by omega), add_zero]

theorem p85_6a_V_odd (p q r d e f : ℝ) (k : ℕ)
    (hk : k ≤ 9) (ho : k % 2 = 1) :
    iteratedDeriv k (p84_4c1_V p q r d e f) 0 = 0 := by
  rw [p85_opt3e_physical_V]
  unfold p85_opt3e_V
  have hK : ∀ m ≤ 10, m % 2 = 1 → p85_opt3d_K p q r d e f m = 0 := by
    intro m hm hodd
    exact p85_6a_K_odd p q r d e f m (by omega) hodd
  rw [p85_6a_M2_odd p q r d e f k hk ho,
    p85_6a_pair_odd _ _ k 0 0 hK hK (by omega) (by omega)]
  ring

theorem p85_6a_F_ninth (p q r d e f : ℝ) :
    iteratedDeriv 9 (p84_4c2_D p q r d e f) 0 = 0 := by
  rw [p85_opt3e_physical_F]
  unfold p85_opt3e_F
  have hv : p85_opt3e_V p q r d e f 9 = 0 := by
    rw [← p85_opt3e_physical_V]
    exact p85_6a_V_odd p q r d e f 9 (by decide) (by decide)
  have h1 := p85_6a_K_odd p q r d e f 1 (by decide) (by decide)
  have h3 := p85_6a_K_odd p q r d e f 3 (by decide) (by decide)
  have h5 := p85_6a_K_odd p q r d e f 5 (by decide) (by decide)
  have h7 := p85_6a_K_odd p q r d e f 7 (by decide) (by decide)
  have h9 := p85_6a_K_odd p q r d e f 9 (by decide) (by decide)
  simp only [hv, p85_opt3e_pair, p85_opt3e_J, Nat.reduceAdd,
    h1, h3, h5, h7, h9, zero_mul, mul_zero, add_zero, zero_add, sub_zero]

#print axioms p85_6a_phase_odd
#print axioms p85_6a_probability_odd
#print axioms p85_6a_moment_odd
#print axioms p85_6a_K_odd
#print axioms p85_6a_M2_odd
#print axioms p85_6a_pair_odd
#print axioms p85_6a_V_odd
#print axioms p85_6a_F_ninth

end Lanzarini
