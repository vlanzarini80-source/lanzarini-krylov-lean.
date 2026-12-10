import P86_10_CriticalTaylorAssembly

open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

-- Derivative parity is propagated through the actual derivative tower.
theorem p86_F_tower_parity (X : ℕ → ℝ → ℝ)
    (hx : ∀ k t, HasDerivAt (X k) (X (k+1) t) t)
    (he : ∀ t, X 0 (-t) = X 0 t) :
    ∀ k t, X k (-t) = (-1 : ℝ)^k * X k t := by
  intro k
  induction k with
  | zero => intro t; simpa using he t
  | succ k ih =>
    intro t
    have hfun : (fun s : ℝ => X k (-s)) =
        (fun s : ℝ => (-1 : ℝ)^k * X k s) := funext ih
    have hleft := (hx k (-t)).comp t ((hasDerivAt_id t).neg)
    change HasDerivAt (fun s : ℝ => X k (-s)) (X (k+1) (-t) * (-1)) t at hleft
    rw [hfun] at hleft
    have hright := (hx k t).const_mul ((-1 : ℝ)^k)
    have h := hleft.unique hright
    rw [pow_succ]
    linarith

theorem p86_F_odd_jet_zero (X : ℕ → ℝ → ℝ)
    (hx : ∀ k t, HasDerivAt (X k) (X (k+1) t) t)
    (he : ∀ t, X 0 (-t) = X 0 t) (k : ℕ) :
    X (2*k+1) 0 = 0 := by
  have h := p86_F_tower_parity X hx he (2*k+1) 0
  rw [neg_zero, pow_add, pow_mul] at h
  norm_num at h
  linarith

-- The two moments share their first three jets: only site one
-- contributes to a nonzero weighted second derivative.
theorem p86_F_initial_moment (N : ℕ) (a b : Fin N → ℝ)
    (z : Fin N) (hz : z.val = 0) (hN : 2 ≤ N)
    (w : Fin N → ℝ) (hw : w z = 0)
    (k : ℕ) (hk : k ≤ 2) :
    p85_2_momentJet N a b (p86_G_e0 z) w k 0 =
      if k = 2 then 2 * w ⟨1, by omega⟩ * b z ^ 2 else 0 := by
  unfold p85_2_momentJet
  let u : Fin N := ⟨1, by omega⟩
  rw [Finset.sum_eq_single u]
  · have hu : u.val = 1 := rfl
    have h0 := p86_WZ_support N a b z u hz 0 (by omega)
    have h1 : p86_WZ N a b z u 1 0 = -Complex.I * (b z : ℂ) := by
      rw [p86_WZ_entry N a b z u 1]
      simp [p86_D_gen, pow_one, jacobiComplex, jacobiReal, jacobiRealEntry,
        show u ≠ z by intro e; have := congrArg Fin.val e; omega,
        show u.val+1 ≠ z.val by omega, show z.val+1 = u.val by omega]
    change w u * (p85_2_pairJet (p86_WZ N a b z u)
      (p86_WZ N a b z u) k 0 0 0).re = _
    interval_cases k <;> simp [p85_2_pairJet, h0, h1, Complex.mul_re,
      Complex.mul_im, Complex.star_def, u] <;> ring
  · intro j hj hju
    change w j * (p85_2_pairJet (p86_WZ N a b z j)
      (p86_WZ N a b z j) k 0 0 0).re = 0
    by_cases hjz : j = z
    · simp [hjz, hw]
    · have hpos : 0 < j.val := by
        by_contra hn
        apply hjz
        exact Fin.ext (by omega)
      have hne : j.val ≠ 1 := fun e => hju (Fin.ext e)
      have h0 := p86_WZ_support N a b z j hz 0 (by omega)
      have h1 := p86_WZ_support N a b z j hz 1 (by omega)
      interval_cases k <;> simp [p85_2_pairJet, h0, h1]
  · simp

theorem p86_F_variance_initial_jet (N : ℕ) (a b : Fin N → ℝ)
    (z : Fin N) (hz : z.val = 0) (hN : 2 ≤ N) (k : ℕ) (hk : k ≤ 2) :
    p86_1_V N a b (p86_G_e0 z) k 0 = if k = 2 then 2 * b z ^ 2 else 0 := by
  have hK (l : ℕ) (hl : l ≤ 2) :
      p86_1_K N a b (p86_G_e0 z) l 0 =
        if l = 2 then 2 * b z ^ 2 else 0 := by
    unfold p86_1_K
    rw [p86_F_initial_moment N a b z hz hN _ (by simp [hz]) l hl]
    simp
  have hM (l : ℕ) (hl : l ≤ 2) :
      p86_1_M N a b (p86_G_e0 z) l 0 =
        if l = 2 then 2 * b z ^ 2 else 0 := by
    unfold p86_1_M
    rw [p86_F_initial_moment N a b z hz hN _ (by simp [hz]) l hl]
    simp
  interval_cases k <;> simp [p86_1_V, p85_3_realPairJet, hK, hM]

theorem p86_F_variance_zero_bridge (N : ℕ) (a b : Fin N → ℝ)
    (z : Fin N) (t : ℝ) :
    p86_1_V N a b (p86_G_e0 z) 0 t =
      krylovVarianceAt N a b t (p86_G_e0 z) := by
  have h := p86_1_V_physical N a b (p86_G_e0 z) 0 t
  simpa [krylovVarianceAt, krylovVariance, krylovComplexity,
    krylovSecondMoment] using h.symm

theorem p86_F_variance_third_zero (N : ℕ) (a b : Fin N → ℝ)
    (z : Fin N) : p86_1_V N a b (p86_G_e0 z) 3 0 = 0 := by
  have h := p86_F_odd_jet_zero (p86_1_V N a b (p86_G_e0 z))
    (p86_1_V_step N a b (p86_G_e0 z))
    (by intro t; rw [p86_F_variance_zero_bridge, p86_F_variance_zero_bridge, p86_R_V_even]) 1
  exact h

#print axioms p86_F_tower_parity
#print axioms p86_F_odd_jet_zero
#print axioms p86_F_initial_moment
#print axioms p86_F_variance_initial_jet
#print axioms p86_F_variance_zero_bridge
#print axioms p86_F_variance_third_zero
end
end Lanzarini
