import P86_3j_FinalGlobalAssembly

namespace Lanzarini
noncomputable section

def p86_G_e0 {N : ℕ} (z : Fin N) : Fin N → ℂ :=
  fun j => if j = z then 1 else 0

theorem p86_G_initial_norm (N : ℕ) (z : Fin N) :
    jacobiNormSq (p86_G_e0 z) = 1 := by
  classical
  unfold jacobiNormSq
  rw [Finset.sum_eq_single z]
  · simp [p86_G_e0]
  · intro j _ hj
    simp [p86_G_e0, hj]
  · simp

theorem p86_G_H_column (N : ℕ) (a b : Fin N → ℝ) (z j : Fin N) :
    ((jacobiComplex N a b).mulVec (p86_G_e0 z)) j =
      jacobiComplex N a b j z := by
  simp only [Matrix.mulVec, dotProduct, p86_G_e0, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem p86_G_initial_mean (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) :
    p76_energyMean N a b (p86_G_e0 z) = a z := by
  unfold p76_energyMean jacobiInner
  rw [Finset.sum_eq_single z]
  · rw [p86_G_H_column]
    simp [p86_G_e0, jacobiComplex, jacobiReal, jacobiRealEntry]
  · intro j _ hj
    simp [p86_G_e0, hj]
  · simp

theorem p86_G_initial_variance (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val = 0) (hN : 2 ≤ N) :
    p76_energyVariance N a b (p86_G_e0 z) = b z ^ 2 := by
  let o : Fin N := ⟨1, by omega⟩
  have ho : o.val = 1 := rfl
  have hcenter (j : Fin N) :
      p76_centeredEnergy N a b (p86_G_e0 z) j =
        if j = o then (b z : ℂ) else 0 := by
    unfold p76_centeredEnergy
    rw [p86_G_initial_mean, p86_G_H_column]
    by_cases hjz : j = z
    · subst j
      have hzo : z ≠ o := by intro e; have := congrArg Fin.val e; omega
      simp [p86_G_e0, jacobiComplex, jacobiReal, jacobiRealEntry, hzo]
    · have hback : j.val + 1 ≠ z.val := by omega
      by_cases hjo : j = o
      · subst j
        simp [p86_G_e0, jacobiComplex, jacobiReal, jacobiRealEntry, hjz, hback,
          show z.val + 1 = o.val by omega]
      · have hf : z.val + 1 ≠ j.val := by
          intro e
          apply hjo
          exact Fin.ext (by omega)
        simp [p86_G_e0, jacobiComplex, jacobiReal, jacobiRealEntry, hjz, hback, hf, hjo]
  unfold p76_energyVariance jacobiNormSq
  rw [Finset.sum_eq_single o]
  · simp [hcenter, Complex.normSq_ofReal, pow_two]
  · intro j _ hj
    simp [hcenter, hj]
  · simp

theorem p86_G_energy_variance_at (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val = 0) (hN : 2 ≤ N) (t : ℝ) :
    p76_energyVarianceAt N a b t (p86_G_e0 z) = b z ^ 2 := by
  rw [p76_energyVarianceAt_identity N a b t _ (p86_G_initial_norm N z),
    p77_1b_hamiltonian_intertwining, jacobiNormSq_state, p77_2_energyMean_conserved,
    ← p76_energyVariance_identity N a b _ (p86_G_initial_norm N z)]
  exact p86_G_initial_variance N a b z hz hN

theorem p86_G_physical_gram (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val = 0) (hN : 2 ≤ N) (t : ℝ) :
    b z ^ 2 * krylovVarianceAt N a b t (p86_G_e0 z) -
      (deriv (fun s : ℝ => krylovComplexityAt N a b s (p86_G_e0 z)) t)^2 / 4 =
      krylovGramSum
        (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
        (fun j => -Complex.I *
          p76_centeredEnergy N a b (jacobiState N a b t (p86_G_e0 z)) j) +
      (jacobiInner
        (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
        (fun j => -Complex.I *
          p76_centeredEnergy N a b (jacobiState N a b t (p86_G_e0 z)) j)).im ^ 2 := by
  have h := p78_1_exact_speed_residual N a b t (p86_G_e0 z) (p86_G_initial_norm N z)
  rw [p86_G_energy_variance_at N a b z hz hN t] at h
  rw [(p78_2_speedChannel_derivative N a b t (p86_G_e0 z) (p86_G_initial_norm N z)).deriv]
  linear_combination (1/4 : ℝ) * h

theorem p86_G_u_bridge (N : ℕ) (a b : Fin N → ℝ) (psi : Fin N → ℂ)
    (j : Fin N) (t : ℝ) :
    p86_3b_u N a b psi j 0 t =
      krylovCenteredState (jacobiState N a b t psi) j := by
  simp [p86_3b_u, p86_3b_product, p86_3b_center, p85_2_z, p86_1_K,
    p85_2_momentJet, p85_2_probabilityJet_zero, krylovCenteredState,
    krylovComplexity, Complex.ofReal_sub]

theorem p86_G_velocity_bridge (N : ℕ) (a b : Fin N → ℝ) (psi : Fin N → ℂ)
    (j : Fin N) (t : ℝ) :
    p85_2_z N a b psi j 1 t =
      -Complex.I * ((jacobiComplex N a b).mulVec (jacobiState N a b t psi)) j := by
  simp [p85_2_z, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem p86_G_wedge_bridge (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val = 0) (ha : a z = 0) (i j : Fin N) (t : ℝ) :
    p86_3b_wedge N a b (p86_G_e0 z) i j 0 t =
      krylovGramCoordinate
        (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
        (fun l => -Complex.I *
          p76_centeredEnergy N a b (jacobiState N a b t (p86_G_e0 z)) l) i j := by
  have hm : p76_energyMean N a b (jacobiState N a b t (p86_G_e0 z)) = 0 := by
    rw [p77_2_energyMean_conserved, p86_G_initial_mean, ha]
  simp only [p86_3b_wedge, p86_3b_product, p86_G_u_bridge,
    Nat.zero_add, p86_G_velocity_bridge, krylovGramCoordinate, p76_centeredEnergy,
    hm, Complex.ofReal_zero, zero_mul, sub_zero]

#print axioms p86_G_initial_norm
#print axioms p86_G_H_column
#print axioms p86_G_initial_mean
#print axioms p86_G_initial_variance
#print axioms p86_G_energy_variance_at
#print axioms p86_G_physical_gram
#print axioms p86_G_u_bridge
#print axioms p86_G_velocity_bridge
#print axioms p86_G_wedge_bridge

end
end Lanzarini
