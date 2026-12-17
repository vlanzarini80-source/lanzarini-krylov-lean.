import KrylovNumber
-- Exact prior proof bodies; reduced import list for local restoration.
open scoped Matrix.Norms.Operator
namespace Lanzarini
noncomputable section
theorem p86_physical_matrix_shift (N : ℕ) (a b : Fin N → ℝ) (c : ℝ) :
    jacobiComplex N (fun j => a j + c) b =
      jacobiComplex N a b + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [jacobiComplex,jacobiReal,jacobiRealEntry,Matrix.one_apply]
  · simp [jacobiComplex,jacobiReal,jacobiRealEntry,Matrix.one_apply,hij]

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


#print axioms p86_physical_matrix_shift
#print axioms p86_gauge_propagator
#print axioms p86_gauge_probability
#print axioms p86_gauge_complexity
end
end Lanzarini
