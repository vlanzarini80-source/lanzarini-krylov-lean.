import P86_3j15_CoherentAmplitudeConstruction

open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

theorem p86_3j16_upper_first_row_bound (N : ℕ) (b : Fin N → ℝ)
    (i j : Fin N) (r : ℕ) (hi : i.val = 1)
    (hj : r+2 < j.val) :
    p86_3i2_wedge N b i j 0 =O[𝓝 0] (fun t : ℝ => t^(r+5)) := by
  apply p86_3j3_taylor_tower (p86_3i2_wedge N b i j)
  · intro k t
    exact p86_3b_wedge_step N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) i j k t
  · intro k hk
    have he := p86_3b_wedge_iterated N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) i j k 0
    exact he.symm.trans (p86_3j_upper_first_row N b i j r k hi hj (by omega))

theorem p86_3j16_diagonal_wedge (N : ℕ) (b : Fin N → ℝ)
    (i : Fin N) (k : ℕ) (t : ℝ) :
    p86_3i2_wedge N b i i k t = 0 := by
  simp [p86_3i2_wedge, p86_3b_wedge]

theorem p86_3j16_plucker_zero (N : ℕ) (b : Fin N → ℝ)
    (i j l : Fin N) (t : ℝ)
    (hi : p86_3i2_wedge N b l i 0 t = 0)
    (hj : p86_3i2_wedge N b l j 0 t = 0)
    (hl : p86_3b_u N (fun _ => 0) b
      (fun k => if k.val = 0 then 1 else 0) l 0 t ≠ 0) :
    p86_3i2_wedge N b i j 0 t = 0 := by
  have e := p86_3j_physical_plucker N b i j l t
  rw [hi, hj, mul_zero, mul_zero, sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_left hl

theorem p86_3j16_zero_center_support (N : ℕ) (b : Fin N → ℝ)
    (j : Fin N) (hj : j.val = 0) (k : ℕ) (hk : k < 2) :
    p86_3b_u N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) j k 0 = 0 := by
  have h0 := p86_3h_K_zero N b
  have h1 := p86_3h_K_first N b
  unfold p86_3h_K at h0 h1
  rw [p85_2_moment_iteratedDeriv] at h0 h1
  have K0 : p86_1_K N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) 0 0 = 0 := h0
  have K1 : p86_1_K N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) 1 0 = 0 := h1
  have C0 : p86_3b_center N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) j 0 0 = 0 := by
    simp only [p86_3b_center, if_pos rfl, hj, K0, Nat.cast_zero,
      Complex.ofReal_zero, sub_zero]
  have C1 : p86_3b_center N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) j 1 0 = 0 := by
    simp only [p86_3b_center, Nat.one_ne_zero, if_false, K1,
      Complex.ofReal_zero, sub_zero]
  have he : k = 0 ∨ k = 1 := by omega
  rcases he with rfl | rfl
  · simp only [p86_3b_u, p86_3b_product, C0, zero_mul]
  · simp only [p86_3b_u, p86_3b_product, Nat.zero_add, C0, C1,
      zero_mul, add_zero]

#print axioms p86_3j16_plucker_zero
#print axioms p86_3j16_zero_center_support
#print axioms p86_3j16_upper_first_row_bound
#print axioms p86_3j16_diagonal_wedge
end
end Lanzarini
