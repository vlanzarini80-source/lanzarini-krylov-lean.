import P86_9_ResidualParityAssembly

open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

-- Taylor coefficient obtained from the actual differentiated tower.
theorem p86_T_taylor_leading (X : ℕ → ℝ → ℂ)
    (hx : ∀ k t, HasDerivAt (X k) (X (k+1) t) t)
    (n : ℕ) (hz : ∀ k < n, X k 0 = 0) :
    (fun t : ℝ => X 0 t - X n 0 / (n.factorial : ℂ) * (t : ℂ)^n)
      =O[𝓝 0] (fun t : ℝ => t^(n+1)) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (X 0) := by
    apply (contDiff_iff_iteratedDeriv (n := (⊤ : ℕ∞))).mpr
    constructor
    · intro k hk
      rw [show iteratedDeriv k (X 0) = X k from funext (p86_3b_complex_tower X hx k)]
      exact continuous_iff_continuousAt.mpr fun t => (hx k t).continuousAt
    · intro k hk
      rw [show iteratedDeriv k (X 0) = X k from funext (p86_3b_complex_tower X hx k)]
      intro t
      exact (hx k t).differentiableAt
  have hall := (contDiff_iff_iteratedDeriv (n := (⊤ : ℕ∞))).mp hs
  have hf : ContDiff ℝ ((n+1 : ℕ) : WithTop ℕ∞) (X 0) := by
    apply (contDiff_iff_iteratedDeriv (n := ((n+1 : ℕ) : ℕ∞))).mpr
    exact ⟨fun k _ => hall.1 k le_top, fun k hk => hall.2 k (lt_of_lt_of_le hk le_top)⟩
  have ht := taylor_isLittleO (f := X 0) (n := n+1) (x₀ := 0)
    (s := Set.univ) convex_univ (Set.mem_univ 0) hf.contDiffOn
  simp only [nhdsWithin_univ, sub_zero] at ht
  have hp (t : ℝ) : taylorWithinEval (X 0) (n+1) Set.univ 0 t =
      X n 0 / (n.factorial : ℂ) * (t : ℂ)^n +
      X (n+1) 0 / ((n+1).factorial : ℂ) * (t : ℂ)^(n+1) := by
    rw [taylor_within_apply]
    simp only [iteratedDerivWithin_univ, sub_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum : (∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹ * t^k) •
        iteratedDeriv k (X 0) 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [p86_3b_complex_tower X hx, hz k (Finset.mem_range.mp hk), smul_zero]
    rw [hsum, zero_add, p86_3b_complex_tower X hx, p86_3b_complex_tower X hx]
    simp [Complex.real_smul, div_eq_mul_inv] <;> ring
  have hc : (fun t : ℝ => X (n+1) 0 / ((n+1).factorial : ℂ) * (t : ℂ)^(n+1))
      =O[𝓝 0] (fun t : ℝ => t^(n+1)) := by
    apply IsBigO.of_bound ‖X (n+1) 0 / ((n+1).factorial : ℂ)‖
    filter_upwards [] with t
    simp [norm_pow]
  have he : (fun t : ℝ => X 0 t - taylorWithinEval (X 0) (n+1) Set.univ 0 t) +
      (fun t : ℝ => X (n+1) 0 / ((n+1).factorial : ℂ) * (t : ℂ)^(n+1)) =
      (fun t : ℝ => X 0 t - X n 0 / (n.factorial : ℂ) * (t : ℂ)^n) := by
    funext t
    simp only [Pi.add_apply, hp]
    ring
  rw [← he]
  exact ht.isBigO.add hc

theorem p86_T_offdiag_expansion (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = 0)
    (z i j : Fin N) (hz : z.val = 0) (hi : i.val = 1) (hj : j.val = r+2)
    (h : ∀ l < r, p86_3i2_omega N b l = 0) :
    (fun t : ℝ => p86_3b_wedge N a b (p86_G_e0 z) i j 0 t -
      ((-Complex.I)^(r+3) * (-2 * (p86_3c_edge N b 0 : ℂ) *
        (p86_3c_B (p86_3c_edge N b) (r+2) : ℂ) *
        (p86_3i2_omega N b r : ℂ)) / ((r+4).factorial : ℂ)) *
        (t : ℂ)^(r+4)) =O[𝓝 0] (fun t : ℝ => t^(r+5)) := by
  have hz' (k : ℕ) (hk : k < r+4) :
      p86_3b_wedge N a b (p86_G_e0 z) i j k 0 = 0 := by
    rw [p86_H_wedge_transfer N a b (r+3) (by omega) ha z i j hz (by omega)
      k (by omega) (Or.inl (by omega)), p86_A_init N z hz]
    exact (p86_3b_wedge_iterated N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) i j k 0).symm.trans
      (p86_3i2_below_critical N b i j hi (by omega) k (by omega))
  have ht := p86_T_taylor_leading _ (p86_3b_wedge_step N a b (p86_G_e0 z) i j)
    (r+4) hz'
  have hc := p86_H_offdiag_critical N a b r ha z i j hz hi hj h
  rw [p86_3b_wedge_iterated] at hc
  simpa only [hc, Nat.add_assoc] using ht

theorem p86_T_diag_expansion (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i j : Fin N) (hz : z.val = 0) (hi : i.val = 1) (hj : j.val = m) :
    (fun t : ℝ => p86_3b_wedge N a b (p86_G_e0 z) i j 0 t -
      (((-Complex.I)^(m+2) * (b z : ℂ) * (a j : ℂ) *
        ∏ l : Fin j.val, (b ⟨l.val, by omega⟩ : ℂ)) / ((m+1).factorial : ℂ)) *
        (t : ℂ)^(m+1)) =O[𝓝 0] (fun t : ℝ => t^(m+2)) := by
  have hz' (k : ℕ) (hk : k < m+1) :
      p86_3b_wedge N a b (p86_G_e0 z) i j k 0 = 0 := by
    rw [p86_H_wedge_transfer N a b m hm ha z i j hz (by omega)
      k (by omega) (Or.inl hk), p86_A_init N z hz]
    exact (p86_3b_wedge_iterated N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) i j k 0).symm.trans
      (p86_3i2_below_critical N b i j hi (by omega) k (by omega))
  have ht := p86_T_taylor_leading _ (p86_3b_wedge_step N a b (p86_G_e0 z) i j)
    (m+1) hz'
  have hc := p86_A_critical_derivative N a b m hm ha z i j hz hi hj
  rw [p86_3b_wedge_iterated] at hc
  simpa only [hc, Nat.add_assoc] using ht

-- Exact square coefficient, independent of the value of the amplitude.
theorem p86_T_monomial_square (c : ℂ) (n : ℕ) (t : ℝ) :
    Complex.normSq (c * (t : ℂ)^n) = Complex.normSq c * t^(2*n) := by
  rw [Complex.normSq_mul, map_pow, Complex.normSq_ofReal, ← pow_two t, ← pow_mul]

-- The leading coefficient of a normalized quotient is determined by
-- algebra, once the denominator is nonzero.
theorem p86_T_normalization_identity (R V b C : ℝ) (t : ℝ) (n : ℕ)
    (hb : b ≠ 0) (hv : V ≠ 0) :
    R / (b^2*V) - C / b^4 * t^n =
      ((R - C*t^(n+2)) - (C/b^2)*t^n*(V-b^2*t^2))/(b^2*V) := by
  field_simp [hb, hv]
  ring

#print axioms p86_T_taylor_leading
#print axioms p86_T_offdiag_expansion
#print axioms p86_T_diag_expansion
#print axioms p86_T_monomial_square
#print axioms p86_T_normalization_identity
end
end Lanzarini
