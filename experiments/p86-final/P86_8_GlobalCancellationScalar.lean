import P86_7_GeneralDiagonalWedgeHierarchy

open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

theorem p86_S_wedge_difference_bound (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i j : Fin N) (hz : z.val = 0) (hij : i.val < j.val)
    (hc : ¬ (i.val = 1 ∧ j.val = m)) :
    (fun t : ℝ => p86_3b_wedge N a b (p86_G_e0 z) i j 0 t -
      p86_3i2_wedge N b i j 0 t) =O[𝓝 0] (fun t : ℝ => t^(m+2)) := by
  let X : ℕ → ℝ → ℂ := fun k t => p86_3b_wedge N a b (p86_G_e0 z) i j k t -
    p86_3b_wedge N (fun _ => 0) b (p86_G_e0 z) i j k t
  have hx (k : ℕ) (t : ℝ) : HasDerivAt (X k) (X (k+1) t) t :=
    (p86_3b_wedge_step N a b (p86_G_e0 z) i j k t).sub
      (p86_3b_wedge_step N (fun _ => 0) b (p86_G_e0 z) i j k t)
  have he (k : ℕ) (hk : k < m+2) : X k 0 = 0 :=
    sub_eq_zero.mpr (p86_H_wedge_transfer N a b m hm ha z i j hz hij k
      (by omega) (Or.inr hc))
  have h := p86_3j3_taylor_tower X hx (m+2) he
  simpa only [X, p86_A_init N z hz, p86_3i2_wedge] using h

theorem p86_S_global_noncritical (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = 0)
    (hN : r+2 < N) (h : ∀ l < r, p86_3i2_omega N b l = 0)
    (hb : 0 < p86_3c_edge N b 0) (z i j : Fin N) (hz : z.val = 0)
    (hij : i.val < j.val)
    (hc : ¬ (i.val = 1 ∧ j.val = r+2))
    (hd : ¬ (i.val = 1 ∧ j.val = r+3)) :
    p86_3b_wedge N a b (p86_G_e0 z) i j 0 =O[𝓝 0]
      (fun t : ℝ => t^(r+5)) := by
  have h1 := p86_S_wedge_difference_bound N a b (r+3) (by omega) ha z i j hz hij hd
  have h2 := p86_FJ_global_noncritical N b r i j hN h hb hij hc
  have he : (fun t : ℝ => p86_3b_wedge N a b (p86_G_e0 z) i j 0 t -
      p86_3i2_wedge N b i j 0 t) + p86_3i2_wedge N b i j 0 =
      p86_3b_wedge N a b (p86_G_e0 z) i j 0 := by
    funext t
    simp
  rw [← he]
  exact h1.add h2

theorem p86_S_pair_im_zero (X Y : ℕ → ℝ → ℂ) (k u v : ℕ)
    (hx : ∀ l, (X l 0).im = 0) (hy : ∀ l, (Y l 0).im = 0) :
    (p85_2_pairJet X Y k u v 0).im = 0 := by
  induction k generalizing u v with
  | zero => simp [p85_2_pairJet, Complex.mul_im, Complex.star_def, hx, hy]
  | succ k ih => simp only [p85_2_pairJet, Complex.add_im, ih, add_zero]

-- Transfer the complete scalar inner-product jet, with no parity
-- assumption on the perturbed evolution.
def p86_S_inner (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (k : ℕ) (t : ℝ) : ℂ :=
  ∑ j : Fin N, p85_2_pairJet (p86_3b_u N a b (p86_G_e0 z) j)
    (fun l => p86_WZ N a b z j (l+1)) k 0 0 t

theorem p86_S_inner_step (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (p86_S_inner N a b z k) (p86_S_inner N a b z (k+1) t) t := by
  unfold p86_S_inner
  apply HasDerivAt.fun_sum
  intro j hj
  exact p85_2_pairJet_hasDerivAt _ _ (p86_3b_u_step N a b (p86_G_e0 z) j)
    (fun l s => p85_2_z_hasDerivAt N a b (p86_G_e0 z) j (l+1) s) k 0 0 t

theorem p86_S_inner_transfer (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z : Fin N) (hz : z.val = 0) (k : ℕ) (hk : k < 2*m) :
    p86_S_inner N a b z k 0 = p86_S_inner N (fun _ => 0) b z k 0 := by
  unfold p86_S_inner
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h0 : j.val = 0
  · apply p86_W_pair_agree _ _ _ _ 2 0 k 0 0
    · exact p86_H_zero_u_support N a b m hm ha z j hz h0
    · exact p86_H_zero_u_support N (fun _ => 0) b m hm (by intros; rfl) z j hz h0
    · intro l hl; omega
    · intro l hl; omega
    · intro l h1 h2 h3
      exact p86_A_u_agree N a b m ha z j hz l (by omega) (by omega)
    · intro l h1 h2 h3
      exact p86_WZ_agree N a b m ha z j hz (l+1) (by omega)
  · apply p86_W_pair_agree _ _ _ _ j.val (j.val-1) k 0 0
    · exact p86_A_u_support N a b z j hz
    · exact p86_A_u_support N (fun _ => 0) b z j hz
    · intro l hl; exact p86_WZ_support N a b z j hz (l+1) (by omega)
    · intro l hl; exact p86_WZ_support N (fun _ => 0) b z j hz (l+1) (by omega)
    · intro l h1 h2 h3
      exact p86_A_u_agree N a b m ha z j hz l (by omega) (by omega)
    · intro l h1 h2 h3
      exact p86_WZ_agree N a b m ha z j hz (l+1) (by omega)

-- At the origin, the zero diagonal state jets all have the same site
-- phase whenever nonzero. The shifted velocity retains that phase.
theorem p86_S_phase_pair (X Y : ℕ → ℝ → ℂ) (c : ℂ) (k u v : ℕ)
    (hx : ∀ l, ∃ x : ℝ, X l 0 = c * (x : ℂ))
    (hy : ∀ l, ∃ y : ℝ, Y l 0 = c * (y : ℂ)) :
    (p85_2_pairJet X Y k u v 0).im = 0 := by
  induction k generalizing u v with
  | zero =>
    obtain ⟨x, ex⟩ := hx u
    obtain ⟨y, ey⟩ := hy v
    rw [p85_2_pairJet, ex, ey]
    simp [Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring
  | succ k ih => simp only [p85_2_pairJet, Complex.add_im, ih, add_zero]

theorem p86_S_zero_state_phase (N : ℕ) (b : Fin N → ℝ) (z j : Fin N)
    (hz : z.val = 0) (k : ℕ) :
    ∃ x : ℝ, p86_WZ N (fun _ => 0) b z j k 0 =
      (-Complex.I)^j.val * (x : ℂ) := by
  by_cases hp : k % 2 = j.val % 2
  · have h := p86_3g_state_tower N b j k
    rw [p86_3d_phase_bridge] at h
    change p85_2_z N (fun _ => 0) b (p86_G_e0 z) j k 0 = _
    rw [p86_A_init N z hz, h]
    by_cases hk : k < j.val
    · have hzero := p86_3g_state_zero N b j k hk
      rw [h] at hzero
      exact ⟨0, by simpa using hzero⟩
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, k = j.val+2*d := by
        exact ⟨(k-j.val)/2, by omega⟩
      rw [hd, pow_add, pow_mul]
      refine ⟨(-1:ℝ)^d * _, ?_⟩
      push_cast
      have hi : (-Complex.I)^2 = -1 := by simp [pow_two, Complex.I_mul_I]
      rw [hi]
      ring
  · refine ⟨0, ?_⟩
    change p85_2_z N (fun _ => 0) b (p86_G_e0 z) j k 0 = _
    rw [p86_A_init N z hz, p86_3g_state_parity N b j k hp]
    simp

theorem p86_S_zero_u_phase (N : ℕ) (b : Fin N → ℝ) (z j : Fin N)
    (hz : z.val = 0) (k : ℕ) :
    ∃ x : ℝ, p86_3b_u N (fun _ => 0) b (p86_G_e0 z) j k 0 =
      (-Complex.I)^j.val * (x : ℂ) := by
  have h (k u v : ℕ) : ∃ x : ℝ,
      p86_3b_product (p86_3b_center N (fun _ => 0) b (p86_G_e0 z) j)
        (p86_WZ N (fun _ => 0) b z j) k u v 0 =
        (-Complex.I)^j.val * (x : ℂ) := by
    induction k generalizing u v with
    | zero =>
      obtain ⟨x, ex⟩ := p86_S_zero_state_phase N b z j hz v
      refine ⟨((if u = 0 then j.val else 0 : ℕ) : ℝ) * x -
        p86_1_K N (fun _ => 0) b (p86_G_e0 z) u 0 * x, ?_⟩
      rw [p86_3b_product, ex]
      unfold p86_3b_center
      split <;> simp_all <;> push_cast <;> ring
    | succ k ih =>
      obtain ⟨x, ex⟩ := ih (u+1) v
      obtain ⟨y, ey⟩ := ih u (v+1)
      refine ⟨x+y, ?_⟩
      rw [p86_3b_product, ex, ey]
      push_cast
      ring
  exact h k 0 0

theorem p86_S_inner_im_zero (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z : Fin N) (hz : z.val = 0) (k : ℕ) (hk : k < 2*m) :
    (p86_S_inner N a b z k 0).im = 0 := by
  rw [p86_S_inner_transfer N a b m hm ha z hz k hk]
  unfold p86_S_inner
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j hj
  exact p86_S_phase_pair _ _ ((-Complex.I)^j.val) k 0 0
    (p86_S_zero_u_phase N b z j hz)
    (fun l => p86_S_zero_state_phase N b z j hz (l+1))

theorem p86_S_scalar_bound (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z : Fin N) (hz : z.val = 0) :
    (fun t : ℝ => ((p86_S_inner N a b z 0 t).im : ℂ)) =O[𝓝 0]
      (fun t : ℝ => t^(2*m)) := by
  let X : ℕ → ℝ → ℂ := fun k t => ((p86_S_inner N a b z k t).im : ℂ)
  have hx (k : ℕ) (t : ℝ) : HasDerivAt (X k) (X (k+1) t) t := by
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (p86_S_inner_step N a b z k t)).ofReal_comp
  have hz' (k : ℕ) (hk : k < 2*m) : X k 0 = 0 := by
    simp [X, p86_S_inner_im_zero N a b m hm ha z hz k hk]
  exact p86_3j3_taylor_tower X hx (2*m) hz'

theorem p86_S_inner_bridge (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (ha : a z = 0) (t : ℝ) :
    p86_S_inner N a b z 0 t =
      jacobiInner (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
        (fun l => -Complex.I * p76_centeredEnergy N a b
          (jacobiState N a b t (p86_G_e0 z)) l) := by
  have hm : p76_energyMean N a b (jacobiState N a b t (p86_G_e0 z)) = 0 := by
    rw [p77_2_energyMean_conserved, p86_G_initial_mean, ha]
  simp only [p86_S_inner, p85_2_pairJet, p86_G_u_bridge, p86_WZ, Nat.zero_add,
    p86_G_velocity_bridge, jacobiInner, p76_centeredEnergy, hm,
    Complex.ofReal_zero, zero_mul, sub_zero]

theorem p86_S_physical_scalar_bound (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z : Fin N) (hz : z.val = 0) :
    (fun t : ℝ => ((jacobiInner
      (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
      (fun l => -Complex.I * p76_centeredEnergy N a b
        (jacobiState N a b t (p86_G_e0 z)) l)).im : ℂ)) =O[𝓝 0]
      (fun t : ℝ => t^(2*m)) := by
  simpa only [p86_S_inner_bridge N a b z (ha z (by omega))] using
    p86_S_scalar_bound N a b m hm ha z hz

#print axioms p86_S_wedge_difference_bound
#print axioms p86_S_global_noncritical
#print axioms p86_S_pair_im_zero
#print axioms p86_S_inner_step
#print axioms p86_S_inner_transfer
#print axioms p86_S_phase_pair
#print axioms p86_S_zero_state_phase
#print axioms p86_S_zero_u_phase
#print axioms p86_S_inner_im_zero
#print axioms p86_S_scalar_bound
#print axioms p86_S_inner_bridge
#print axioms p86_S_physical_scalar_bound

end
end Lanzarini
