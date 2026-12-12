import P86_Theorem81Physical
open Filter Asymptotics
open scoped Topology Matrix.Norms.Operator
namespace Lanzarini
noncomputable section

theorem p86_gauge_propagator (N : ℕ) (a b : Fin N → ℝ) (c t : ℝ) :
    jacobiPropagator N (fun j => a j+c) b t =
      Complex.exp ((-(t : ℂ))*Complex.I*(c : ℂ)) • jacobiPropagator N a b t := by
  let G := jacobiEvolutionGenerator N a b t
  let q : ℂ := (-(t : ℂ))*Complex.I*(c : ℂ)
  have hg : jacobiEvolutionGenerator N (fun j => a j+c) b t =
      q • (1 : Matrix (Fin N) (Fin N) ℂ) + G := by
    unfold G q jacobiEvolutionGenerator
    rw [p86_physical_matrix_shift, smul_add, smul_smul, add_comm]
  have hc : Commute (q • (1 : Matrix (Fin N) (Fin N) ℂ)) G := by
    change (q • (1 : Matrix (Fin N) (Fin N) ℂ))*G = G*(q • (1 : Matrix (Fin N) (Fin N) ℂ))
    simp [Matrix.smul_mul, Matrix.mul_smul]
  have he : NormedSpace.exp ℂ (q • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      Complex.exp q • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have hh := (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix (Fin N) (Fin N) ℂ) q).symm
    rw [← Complex.exp_eq_exp_ℂ] at hh
    simpa only [Algebra.algebraMap_eq_smul_one] using hh
  unfold jacobiPropagator
  rw [hg, Matrix.exp_add_of_commute ℂ _ _ hc, he, Matrix.smul_mul, one_mul]

theorem p86_gauge_probability (N : ℕ) (a b : Fin N → ℝ) (c t : ℝ)
    (psi : Fin N → ℂ) (j : Fin N) :
    Complex.normSq (jacobiState N (fun k => a k+c) b t psi j) =
      Complex.normSq (jacobiState N a b t psi j) := by
  have hp : Complex.normSq (Complex.exp ((-(t : ℂ))*Complex.I*(c : ℂ))) = 1 := by
    rw [← Complex.sq_norm, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  unfold jacobiState
  rw [p86_gauge_propagator, Matrix.smul_mulVec]
  change Complex.normSq (Complex.exp ((-(t : ℂ))*Complex.I*(c : ℂ)) *
    (jacobiPropagator N a b t).mulVec psi j) = _
  rw [Complex.normSq_mul, hp, one_mul]

theorem p86_gauge_complexity (N : ℕ) (a b : Fin N → ℝ) (c : ℝ)
    (psi : Fin N → ℂ) :
    (fun t => krylovComplexityAt N (fun j => a j+c) b t psi) =
      (fun t => krylovComplexityAt N a b t psi) := by
  funext t
  unfold krylovComplexityAt krylovComplexity
  simp only [p86_gauge_probability]

theorem p86_gauge_variance (N : ℕ) (a b : Fin N → ℝ) (c t : ℝ)
    (psi : Fin N → ℂ) :
    krylovVarianceAt N (fun j => a j+c) b t psi =
      krylovVarianceAt N a b t psi := by
  unfold krylovVarianceAt krylovVariance krylovSecondMoment krylovComplexity
  simp only [p86_gauge_probability]

theorem p86_gauge_residual (N : ℕ) (a b : Fin N → ℝ) (c t : ℝ) (z : Fin N) :
    p86_R_residual N (fun j => a j+c) b z t = p86_R_residual N a b z t := by
  unfold p86_R_residual
  rw [p86_gauge_variance, p86_gauge_complexity]

theorem p86_theorem81_general (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (z : Fin N) (hz : z.val = 0)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = a z)
    (hN : r+2 < N) (h : ∀ l < r, p86_3i2_omega N b l = 0)
    (hb : 0 < p86_3c_edge N b 0) :
    (fun t : ℝ => p86_R_residual N a b z t /
      (b z^2*krylovVarianceAt N a b t (p86_G_e0 z)) -
      (Complex.normSq (p86_N_off N b r) +
        Complex.normSq (p86_N_diag N (fun j => a j-a z) b r z)) /
        b z^4*t^(2*r+6)) =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8)) := by
  let ac : Fin N → ℝ := fun j => a j-a z
  have hac : ∀ j : Fin N, j.val < r+3 → ac j = 0 := by
    intro j hj
    simp [ac,ha j hj]
  have hs : (fun j => ac j + a z) = a := by
    funext j
    simp [ac]
  have hr (t : ℝ) := p86_gauge_residual N ac b (a z) t z
  have hv (t : ℝ) := p86_gauge_variance N ac b (a z) t (p86_G_e0 z)
  have hh := p86_physical_normalized N ac b r hac hN h hb z hz
  simp only [hs] at hr hv
  simpa only [hr,hv,ac] using hh

#print axioms p86_gauge_propagator
#print axioms p86_gauge_probability
#print axioms p86_gauge_complexity
#print axioms p86_gauge_variance
#print axioms p86_gauge_residual
#print axioms p86_theorem81_general
end
end Lanzarini
