import P86_3i2_PhysicalCriticalWedge
import Mathlib.Analysis.Calculus.Taylor

namespace Lanzarini
noncomputable section

#check contDiff_iff_iteratedDeriv
#check contDiff_succ_iff_deriv
#check taylorWithinEval
#check taylor_mean_remainder_bound
#check Asymptotics.IsBigO

private abbrev init3 (N : ℕ) : Fin N → ℂ := fun i => if i.val = 0 then 1 else 0

private theorem pair_parity3 (N : ℕ) (b : Fin N → ℝ) (j : Fin N)
    (k u v : ℕ) (h : (k+u+v)%2 = 1) :
    p85_2_pairJet (p86_3h_z N b j) (p86_3h_z N b j) k u v 0 = 0 := by
  induction k generalizing u v with
  | zero =>
    by_cases hu : u%2 ≠ j.val%2
    · have hz := p86_3g_state_parity N b j u hu
      simp [p85_2_pairJet, p86_3h_z, hz]
    · have hz := p86_3g_state_parity N b j v (by omega)
      simp [p85_2_pairJet, p86_3h_z, hz]
  | succ k ih =>
    simp only [p85_2_pairJet]
    rw [ih (u+1) v (by omega), ih u (v+1) (by omega), add_zero]

theorem p86_3i3_K_odd (N : ℕ) (b : Fin N → ℝ) (k : ℕ) (h : k%2 = 1) :
    p86_1_K N (fun _ => 0) b (init3 N) k 0 = 0 := by
  unfold p86_1_K p85_2_momentJet
  apply Finset.sum_eq_zero
  intro j hj
  change (j.val : ℝ) * (p85_2_pairJet (p86_3h_z N b j) (p86_3h_z N b j) k 0 0 0).re = 0
  rw [pair_parity3 N b j k 0 0 (by omega)]
  simp

private theorem center_parity3 (N : ℕ) (b : Fin N → ℝ) (j : Fin N)
    (k : ℕ) (h : k%2 ≠ 0%2) :
    p86_3b_center N (fun _ => 0) b (init3 N) j k 0 = 0 := by
  unfold p86_3b_center
  rw [p86_3i3_K_odd N b k (by omega)]
  simp [show k ≠ 0 by omega]

private theorem u_parity3 (N : ℕ) (b : Fin N → ℝ) (j : Fin N)
    (k : ℕ) (h : k%2 ≠ j.val%2) :
    p86_3b_u N (fun _ => 0) b (init3 N) j k 0 = 0 := by
  unfold p86_3b_u
  apply p86_3g_product_parity _ _ 0 j.val
  · exact center_parity3 N b j
  · exact p86_3g_state_parity N b j
  · simpa using h

theorem p86_3i3_wedge_parity (N : ℕ) (b : Fin N → ℝ) (i j : Fin N)
    (hi : 0 < i.val) (hj : 0 < j.val) (k : ℕ)
    (h : k%2 ≠ (i.val+j.val-1)%2) :
    iteratedDeriv k (p86_3i2_wedge N b i j 0) 0 = 0 := by
  rw [p86_3i2_wedge, p86_3b_wedge_iterated]
  unfold p86_3b_wedge
  have h1 : p86_3b_product (p86_3b_u N (fun _ => 0) b (init3 N) i)
      (fun l => p86_3h_z N b j (l+1)) k 0 0 0 = 0 := by
    apply p86_3g_product_parity _ _ i.val (j.val-1)
    · exact u_parity3 N b i
    · intro l hl
      exact p86_3g_state_parity N b j (l+1) (by omega)
    · omega
  have h2 : p86_3b_product (p86_3b_u N (fun _ => 0) b (init3 N) j)
      (fun l => p86_3h_z N b i (l+1)) k 0 0 0 = 0 := by
    apply p86_3g_product_parity _ _ j.val (i.val-1)
    · exact u_parity3 N b j
    · intro l hl
      exact p86_3g_state_parity N b i (l+1) (by omega)
    · omega
  exact sub_eq_zero.mpr (h1.trans h2.symm)

theorem p86_3i3_next_zero (N : ℕ) (b : Fin N → ℝ) (i j : Fin N)
    (hi : i.val = 1) (hj : j.val = r+2) :
    iteratedDeriv (r+5) (p86_3i2_wedge N b i j 0) 0 = 0 := by
  apply p86_3i3_wedge_parity N b i j (by omega) (by omega)
  omega

#print axioms p86_3i3_K_odd
#print axioms p86_3i3_wedge_parity
#print axioms p86_3i3_next_zero
end
end Lanzarini
