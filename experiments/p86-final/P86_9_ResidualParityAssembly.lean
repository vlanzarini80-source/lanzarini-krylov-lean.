import P86_8_GlobalCancellationScalar

open Filter Asymptotics
open scoped Topology Matrix.Norms.Operator
namespace Lanzarini
noncomputable section

theorem p86_R_generator_reverse (N : ℕ) (a b : Fin N → ℝ) (t : ℝ) :
    jacobiEvolutionGenerator N a b (-t) =
      (jacobiEvolutionGenerator N a b t).conjTranspose := by
  rw [jacobiEvolutionGenerator_conjTranspose]
  simp [jacobiEvolutionGenerator, neg_smul]

theorem p86_R_generator_symmetric (N : ℕ) (a b : Fin N → ℝ) (t : ℝ) :
    (jacobiEvolutionGenerator N a b t).transpose =
      jacobiEvolutionGenerator N a b t := by
  ext i j
  simp only [Matrix.transpose_apply, jacobiEvolutionGenerator, Matrix.smul_apply,
    jacobiComplex, Matrix.map_apply, jacobiReal]
  rw [jacobiRealEntry_symmetric a b j i]

theorem p86_R_propagator_symmetric (N : ℕ) (a b : Fin N → ℝ) (t : ℝ) :
    (jacobiPropagator N a b t).transpose = jacobiPropagator N a b t := by
  unfold jacobiPropagator
  rw [← Matrix.exp_transpose, p86_R_generator_symmetric]

theorem p86_R_propagator_reverse (N : ℕ) (a b : Fin N → ℝ) (t : ℝ) :
    jacobiPropagator N a b (-t) =
      (jacobiPropagator N a b t).conjTranspose := by
  unfold jacobiPropagator
  rw [p86_R_generator_reverse, Matrix.exp_conjTranspose]

theorem p86_R_state_reverse (N : ℕ) (a b : Fin N → ℝ) (z i : Fin N) (t : ℝ) :
    jacobiState N a b (-t) (p86_G_e0 z) i =
      star (jacobiState N a b t (p86_G_e0 z) i) := by
  have hcol (s : ℝ) : jacobiState N a b s (p86_G_e0 z) i =
      jacobiPropagator N a b s i z := by
    simp only [jacobiState, Matrix.mulVec, dotProduct, p86_G_e0, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hcol, hcol, p86_R_propagator_reverse, Matrix.conjTranspose_apply]
  have hs := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i z)
    (p86_R_propagator_symmetric N a b t)
  exact congrArg star hs

theorem p86_R_probability_even (N : ℕ) (a b : Fin N → ℝ) (z i : Fin N) (t : ℝ) :
    Complex.normSq (jacobiState N a b (-t) (p86_G_e0 z) i) =
      Complex.normSq (jacobiState N a b t (p86_G_e0 z) i) := by
  rw [p86_R_state_reverse]
  simp [Complex.normSq, Complex.star_def]

theorem p86_R_K_even (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) :
    krylovComplexityAt N a b (-t) (p86_G_e0 z) =
      krylovComplexityAt N a b t (p86_G_e0 z) := by
  unfold krylovComplexityAt krylovComplexity
  simp only [p86_R_probability_even]

theorem p86_R_V_even (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) :
    krylovVarianceAt N a b (-t) (p86_G_e0 z) =
      krylovVarianceAt N a b t (p86_G_e0 z) := by
  unfold krylovVarianceAt krylovVariance krylovSecondMoment krylovComplexity
  simp only [p86_R_probability_even]

theorem p86_R_K_deriv_odd (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) :
    deriv (fun s : ℝ => krylovComplexityAt N a b s (p86_G_e0 z)) (-t) =
      -deriv (fun s : ℝ => krylovComplexityAt N a b s (p86_G_e0 z)) t := by
  let f : ℝ → ℝ := fun s => krylovComplexityAt N a b s (p86_G_e0 z)
  have he : (fun s : ℝ => f (-s)) = f := funext (p86_R_K_even N a b z)
  have hf (s : ℝ) : HasDerivAt f (deriv f s) s := by
    have hh := p78_2_speedChannel_derivative N a b s (p86_G_e0 z)
      (p86_G_initial_norm N z)
    exact hh.deriv.symm ▸ hh
  have h := (hf (-t)).comp t ((hasDerivAt_id t).neg)
  change HasDerivAt (fun s : ℝ => f (-s)) (deriv f (-t) * (-1)) t at h
  rw [he] at h
  have eq := h.unique (hf t)
  linarith

def p86_R_residual (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) : ℝ :=
  b z ^ 2 * krylovVarianceAt N a b t (p86_G_e0 z) -
    (deriv (fun s : ℝ => krylovComplexityAt N a b s (p86_G_e0 z)) t)^2 / 4

theorem p86_R_residual_even (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) :
    p86_R_residual N a b z (-t) = p86_R_residual N a b z t := by
  unfold p86_R_residual
  rw [p86_R_V_even, p86_R_K_deriv_odd]
  ring

theorem p86_R_exact_assembly (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val = 0) (hN : 2 ≤ N) (ha : a z = 0) (t : ℝ) :
    p86_R_residual N a b z t =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        Complex.normSq (p86_3b_wedge N a b (p86_G_e0 z) i j 0 t)) +
      (p86_S_inner N a b z 0 t).im^2 := by
  unfold p86_R_residual
  rw [p86_G_physical_gram N a b z hz hN t, p86_S_inner_bridge N a b z ha t]
  unfold krylovGramSum
  simp only [p86_G_wedge_bridge N a b z hz ha]

theorem p86_R_noncritical_square (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = 0)
    (hN : r+2 < N) (h : ∀ l < r, p86_3i2_omega N b l = 0)
    (hb : 0 < p86_3c_edge N b 0) (z i j : Fin N) (hz : z.val = 0)
    (hij : i.val < j.val)
    (hc : ¬ (i.val = 1 ∧ j.val = r+2))
    (hd : ¬ (i.val = 1 ∧ j.val = r+3)) :
    (fun t : ℝ => Complex.normSq (p86_3b_wedge N a b (p86_G_e0 z) i j 0 t))
      =O[𝓝 0] (fun t : ℝ => t^(2*r+10)) := by
  have hw := p86_S_global_noncritical N a b r ha hN h hb z i j hz hij hc hd
  obtain ⟨C, hpos, hC⟩ := hw.exists_pos
  apply Asymptotics.IsBigO.of_bound (C*C)
  filter_upwards [hC.bound] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _), ← Complex.sq_norm]
  have hh := mul_le_mul ht ht (norm_nonneg _) (mul_nonneg (le_of_lt hpos) (norm_nonneg _))
  calc
    _ ≤ (C * ‖t^(r+5)‖)^2 := by simpa [pow_two] using hh
    _ = _ := by
      rw [show 2*r+10 = (r+5)+(r+5) by omega, pow_add t (r+5) (r+5), norm_mul]
      ring

theorem p86_R_scalar_square (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z : Fin N) (hz : z.val = 0) :
    (fun t : ℝ => (p86_S_inner N a b z 0 t).im^2) =O[𝓝 0]
      (fun t : ℝ => t^(4*m)) := by
  have hw := p86_S_scalar_bound N a b m hm ha z hz
  obtain ⟨C,hpos,hC⟩ := hw.exists_pos
  apply Asymptotics.IsBigO.of_bound (C*C)
  filter_upwards [hC.bound] with t ht
  rw [Complex.norm_real] at ht
  have hh := mul_le_mul ht ht (norm_nonneg _) (mul_nonneg (le_of_lt hpos) (norm_nonneg _))
  rw [norm_pow]
  calc
    _ ≤ (C * ‖t^(2*m)‖)^2 := by simpa [pow_two] using hh
    _ = _ := by
      rw [show 4*m = 2*m+2*m by omega, pow_add, norm_mul]
      ring

#print axioms p86_R_generator_reverse
#print axioms p86_R_generator_symmetric
#print axioms p86_R_propagator_symmetric
#print axioms p86_R_propagator_reverse
#print axioms p86_R_state_reverse
#print axioms p86_R_probability_even
#print axioms p86_R_K_even
#print axioms p86_R_V_even
#print axioms p86_R_K_deriv_odd
#print axioms p86_R_residual_even
#print axioms p86_R_exact_assembly
#print axioms p86_R_noncritical_square
#print axioms p86_R_scalar_square
end
end Lanzarini
