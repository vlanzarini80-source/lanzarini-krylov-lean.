import P86_6b_PhysicalCriticalWedge

namespace Lanzarini
noncomputable section

-- The zero site has two orders of centered-state support, not zero.
theorem p86_H_zero_center_support (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i : Fin N) (hz : z.val = 0) (hi : i.val = 0)
    (k : ℕ) (hk : k < 2) :
    p86_3b_center N a b (p86_G_e0 z) i k 0 = 0 := by
  rw [p86_W_center_agree N a b m ha z i hz k (by omega)]
  unfold p86_3b_center
  rw [p86_A_init N z hz]
  have h : p86_1_K N (fun _ => 0) b
      (fun j => if j.val = 0 then 1 else 0) k 0 = 0 := by
    rcases (show k = 0 ∨ k = 1 by omega) with e | e
    · subst k
      have hh := p86_3h_K_zero N b
      unfold p86_3h_K at hh
      rw [p85_2_moment_iteratedDeriv] at hh
      exact hh
    · subst k
      have hh := p86_3h_K_first N b
      unfold p86_3h_K at hh
      rw [p85_2_moment_iteratedDeriv] at hh
      exact hh
  simp [hi, h]

theorem p86_H_zero_u_support (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i : Fin N) (hz : z.val = 0) (hi : i.val = 0)
    (k : ℕ) (hk : k < 2) :
    p86_3b_u N a b (p86_G_e0 z) i k 0 = 0 := by
  unfold p86_3b_u
  apply p86_3g_product_zero _ _ 2 0
  · exact p86_H_zero_center_support N a b m hm ha z i hz hi
  · intro l hl; omega
  · omega

-- A product of centered state and velocity is unchanged except at the
-- critical ordered pair, using the exact support of each factor.
theorem p86_H_product_transfer (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i j : Fin N) (hz : z.val = 0) (hne : i ≠ j)
    (k : ℕ) (hk : k ≤ m+1)
    (hc : k < m+1 ∨ ¬ ((i.val = 1 ∧ j.val = m) ∨ (i.val = m ∧ j.val = 1))) :
    p86_3b_product (p86_3b_u N a b (p86_G_e0 z) i)
      (fun l => p86_WZ N a b z j (l+1)) k 0 0 0 =
    p86_3b_product (p86_3b_u N (fun _ => 0) b (p86_G_e0 z) i)
      (fun l => p86_WZ N (fun _ => 0) b z j (l+1)) k 0 0 0 := by
  have hij : i.val ≠ j.val := fun e => hne (Fin.ext e)
  by_cases hi : i.val = 0
  · apply p86_W_product_agree _ _ _ _ 2 (j.val-1) k 0 0
    · exact p86_H_zero_u_support N a b m hm ha z i hz hi
    · exact p86_H_zero_u_support N (fun _ => 0) b m hm (by intros; rfl) z i hz hi
    · intro l hl; exact p86_WZ_support N a b z j hz (l+1) (by omega)
    · intro l hl; exact p86_WZ_support N (fun _ => 0) b z j hz (l+1) (by omega)
    · intro l h1 h2 h3
      exact p86_A_u_agree N a b m ha z i hz l (by omega) (by omega)
    · intro l h1 h2 h3
      exact p86_WZ_agree N a b m ha z j hz (l+1) (by omega)
  · by_cases hj : j.val = 0
    · have hzero : p86_WZ N (fun _ => 0) b z j 1 0 = 0 := by
        change p85_2_z N (fun _ => 0) b (p86_G_e0 z) j 1 0 = 0
        rw [p86_A_init N z hz]
        exact p86_3g_state_parity N b j 1 (by omega)
      have hzeroa : p86_WZ N a b z j 1 0 = 0 :=
        (p86_WZ_agree N a b m ha z j hz 1 (Or.inr (by omega))).trans hzero
      apply p86_W_product_agree _ _ _ _ i.val 1 k 0 0
      · exact p86_A_u_support N a b z i hz
      · exact p86_A_u_support N (fun _ => 0) b z i hz
      · intro l hl
        have e : l = 0 := by omega
        simpa only [e, Nat.zero_add] using hzeroa
      · intro l hl
        have e : l = 0 := by omega
        simpa only [e, Nat.zero_add] using hzero
      · intro l h1 h2 h3
        exact p86_A_u_agree N a b m ha z i hz l (by omega) (by omega)
      · intro l h1 h2 h3
        exact p86_WZ_agree N a b m ha z j hz (l+1) (by omega)
    · apply p86_W_product_agree _ _ _ _ i.val (j.val-1) k 0 0
      · exact p86_A_u_support N a b z i hz
      · exact p86_A_u_support N (fun _ => 0) b z i hz
      · intro l hl; exact p86_WZ_support N a b z j hz (l+1) (by omega)
      · intro l hl; exact p86_WZ_support N (fun _ => 0) b z j hz (l+1) (by omega)
      · intro l h1 h2 h3
        apply p86_A_u_agree N a b m ha z i hz l (by omega)
        rcases hc with h | h
        · omega
        · by_contra hn
          push_neg at hn
          apply h
          omega
      · intro l h1 h2 h3
        apply p86_WZ_agree N a b m ha z j hz (l+1)
        rcases hc with h | h
        · omega
        · by_contra hn
          push_neg at hn
          apply h
          omega

theorem p86_H_wedge_transfer (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i j : Fin N) (hz : z.val = 0) (hij : i.val < j.val)
    (k : ℕ) (hk : k ≤ m+1)
    (hc : k < m+1 ∨ ¬ (i.val = 1 ∧ j.val = m)) :
    p86_3b_wedge N a b (p86_G_e0 z) i j k 0 =
      p86_3b_wedge N (fun _ => 0) b (p86_G_e0 z) i j k 0 := by
  unfold p86_3b_wedge
  have hne : i ≠ j := by intro e; have := congrArg Fin.val e; omega
  have h1 := p86_H_product_transfer N a b m hm ha z i j hz hne k hk (by
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (by intro e; rcases e with e | e; exact h e; omega))
  have h2 := p86_H_product_transfer N a b m hm ha z j i hz (Ne.symm hne) k hk (by
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (by
        intro e
        rcases e with e | e
        · omega
        · exact h ⟨e.2, e.1⟩))
  exact congrArg₂ (· - ·) h1 h2

theorem p86_H_physical_transfer (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i j : Fin N) (hz : z.val = 0) (hij : i.val < j.val)
    (k : ℕ) (hk : k ≤ m+1)
    (hc : k < m+1 ∨ ¬ (i.val = 1 ∧ j.val = m)) :
    iteratedDeriv k (fun t : ℝ => krylovGramCoordinate
      (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
      (fun l => -Complex.I * p76_centeredEnergy N a b
        (jacobiState N a b t (p86_G_e0 z)) l) i j) 0 =
    iteratedDeriv k (p86_3i2_wedge N b i j 0) 0 := by
  have hfun : (fun t : ℝ => krylovGramCoordinate
      (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
      (fun l => -Complex.I * p76_centeredEnergy N a b
        (jacobiState N a b t (p86_G_e0 z)) l) i j) =
      p86_3b_wedge N a b (p86_G_e0 z) i j 0 := by
    funext t
    exact (p86_G_wedge_bridge N a b z hz (ha z (by omega)) i j t).symm
  rw [hfun, p86_3b_wedge_iterated, p86_H_wedge_transfer N a b m hm ha z i j hz hij k hk hc,
    p86_A_init N z hz]
  exact (p86_3b_wedge_iterated N (fun _ => 0) b
    (fun l => if l.val = 0 then 1 else 0) i j k 0).symm

theorem p86_H_offdiag_critical (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = 0)
    (z i j : Fin N) (hz : z.val = 0) (hi : i.val = 1) (hj : j.val = r+2)
    (h : ∀ l < r, p86_3i2_omega N b l = 0) :
    iteratedDeriv (r+4) (p86_3b_wedge N a b (p86_G_e0 z) i j 0) 0 =
      (-Complex.I)^(r+3) * (-2 * (p86_3c_edge N b 0 : ℂ) *
        (p86_3c_B (p86_3c_edge N b) (r+2) : ℂ) * (p86_3i2_omega N b r : ℂ)) := by
  rw [p86_3b_wedge_iterated,
    p86_H_wedge_transfer N a b (r+3) (by omega) ha z i j hz (by omega)
      (r+4) (by omega) (Or.inr (by omega)), p86_A_init N z hz]
  have hh := p86_3i2_critical_derivative N b i j r hi hj h
  rw [p86_3i2_wedge, p86_3b_wedge_iterated] at hh
  exact hh

-- If the perturbation threshold is beyond the last site, there is no
-- diagonal perturbation anywhere, independently of terminal couplings.
theorem p86_H_terminal (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hN : N ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i j : Fin N) (k : ℕ) (t : ℝ) :
    p86_3b_wedge N a b (p86_G_e0 z) i j k t =
      p86_3b_wedge N (fun _ => 0) b (p86_G_e0 z) i j k t := by
  have h : a = fun _ => 0 := by
    funext l
    exact ha l (by have := l.isLt; omega)
  rw [h]

#print axioms p86_H_zero_center_support
#print axioms p86_H_zero_u_support
#print axioms p86_H_product_transfer
#print axioms p86_H_wedge_transfer
#print axioms p86_H_physical_transfer
#print axioms p86_H_offdiag_critical
#print axioms p86_H_terminal

end
end Lanzarini
