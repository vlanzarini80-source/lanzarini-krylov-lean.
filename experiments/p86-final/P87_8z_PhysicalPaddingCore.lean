import KrylovNumber
import P87_8y_BlockPadding

open scoped BigOperators Matrix.Norms.Operator
namespace Lanzarini
noncomputable section

def p878z_padA {N M : ℕ} (a : Fin N → ℝ) (i : Fin (N+M)) : ℝ :=
  if h : i.val < N then a ⟨i.val,h⟩ else 0

def p878z_padB {N M : ℕ} (b : Fin N → ℝ) (i : Fin (N+M)) : ℝ :=
  if h : i.val+1 < N then b ⟨i.val,by omega⟩ else 0

theorem p878z_padA_inside {N M : ℕ} (a : Fin N → ℝ) (i : Fin N) :
    p878z_padA a (Fin.castAdd M i) = a i := by
  simp [p878z_padA, i.isLt]

theorem p878z_padB_inside {N M : ℕ} (b : Fin N → ℝ) (i : Fin N)
    (hi : i.val+1<N) : p878z_padB b (Fin.castAdd M i) = b i := by
  simp [p878z_padB,hi]

-- The padded Jacobi generator is exactly block diagonal under the canonical Fin equivalence.
theorem p878z_generator_blocks (N M : ℕ) (a b : Fin N → ℝ) (t : ℝ) :
    Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin N ⊕ Fin M ≃ Fin (N+M)).symm
      (jacobiEvolutionGenerator (N+M) (p878z_padA a) (p878z_padB b) t) =
    Matrix.fromBlocks (jacobiEvolutionGenerator N a b t)
      (0 : Matrix (Fin N) (Fin M) ℂ) (0 : Matrix (Fin M) (Fin N) ℂ)
      (0 : Matrix (Fin M) (Fin M) ℂ) := by
  ext i j
  simp only [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]
  rcases i with i|i <;> rcases j with j|j
  · rw [finSumFinEquiv_apply_left,finSumFinEquiv_apply_left,Matrix.fromBlocks_apply₁₁]
    by_cases h : i=j
    · subst j
      simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,p878z_padA_inside]
    · have h' : Fin.castAdd M i ≠ Fin.castAdd M j := by
        intro he; exact h (Fin.ext (congrArg (fun x : Fin (N+M) => x.val) he))
      by_cases h1 : i.val+1=j.val
      · have hb : i.val+1<N := by omega
        simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,h,h',h1,
          p878z_padB_inside b i hb]
      · by_cases h2 : j.val+1=i.val
        · have hb : j.val+1<N := by omega
          simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,h,h',h1,h2,
            p878z_padB_inside b j hb]
        · simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,h,h',h1,h2]
  · rw [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Matrix.fromBlocks_apply₁₂]
    have hn : Fin.castAdd M i ≠ Fin.natAdd N j := by
      intro h; have h' := congrArg Fin.val h; simp at h'; omega
    have h2 : N + j.val + 1 ≠ i.val := by omega
    by_cases h1 : i.val+1=N+j.val
    · have hn' : ¬ i.val+1<N := by omega
      simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,hn,h2,h1,
        p878z_padB,hn']
    · simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,hn,h2,h1]
  · rw [finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Matrix.fromBlocks_apply₂₁]
    have hn : Fin.natAdd N i ≠ Fin.castAdd M j := by
      intro h; have h' := congrArg Fin.val h; simp at h'; omega
    have h1 : N + i.val + 1 ≠ j.val := by omega
    by_cases h2 : j.val+1=N+i.val
    · have hn' : ¬ j.val+1<N := by omega
      simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,hn,h1,h2,
        p878z_padB,hn']
    · simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,hn,h1,h2]
  · rw [finSumFinEquiv_apply_right,finSumFinEquiv_apply_right,Matrix.fromBlocks_apply₂₂]
    have hAi : ¬ N+i.val < N := by omega
    have hBi : ¬ N+i.val+1 < N := by omega
    have hBj : ¬ N+j.val+1 < N := by omega
    simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,p878z_padA,p878z_padB,
      hAi,hBi,hBj]

theorem p878z_generator_power_inside (N M : ℕ) (a b : Fin N → ℝ) (t : ℝ)
    (k : ℕ) (i j : Fin N) :
    (jacobiEvolutionGenerator (N+M) (p878z_padA a) (p878z_padB b) t ^ k)
      (Fin.castAdd M i) (Fin.castAdd M j) =
    (jacobiEvolutionGenerator N a b t ^ k) i j := by
  let e : Fin N ⊕ Fin M ≃ Fin (N+M) := finSumFinEquiv
  have h := congrArg (fun X : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ =>
      X (Sum.inl i) (Sum.inl j))
    (map_pow (Matrix.reindexAlgEquiv ℂ ℂ e.symm)
      (jacobiEvolutionGenerator (N+M) (p878z_padA a) (p878z_padB b) t) k)
  change _ = _ at h
  rw [show Matrix.reindexAlgEquiv ℂ ℂ e.symm
      (jacobiEvolutionGenerator (N+M) (p878z_padA a) (p878z_padB b) t) = _ from
      p878z_generator_blocks N M a b t] at h
  simpa only [Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_symm,e,finSumFinEquiv_apply_left,p878y_block_power_inside] using h

theorem p878z_generator_power_outside (N M : ℕ) (a b : Fin N → ℝ) (t : ℝ)
    (k : ℕ) (i : Fin M) (j : Fin N) :
    (jacobiEvolutionGenerator (N+M) (p878z_padA a) (p878z_padB b) t ^ k)
      (Fin.natAdd N i) (Fin.castAdd M j) = 0 := by
  let e : Fin N ⊕ Fin M ≃ Fin (N+M) := finSumFinEquiv
  have h := congrArg (fun X : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ =>
      X (Sum.inr i) (Sum.inl j))
    (map_pow (Matrix.reindexAlgEquiv ℂ ℂ e.symm)
      (jacobiEvolutionGenerator (N+M) (p878z_padA a) (p878z_padB b) t) k)
  rw [show Matrix.reindexAlgEquiv ℂ ℂ e.symm
      (jacobiEvolutionGenerator (N+M) (p878z_padA a) (p878z_padB b) t) = _ from
      p878z_generator_blocks N M a b t] at h
  simpa only [Matrix.reindexAlgEquiv_apply,Matrix.reindex_apply,Matrix.submatrix_apply,
    Equiv.symm_symm,e,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    p878y_block_power_outside] using h

-- Entry extraction commutes with the convergent exponential series.
theorem p878z_exp_entry {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    NormedSpace.exp ℂ G i j = ∑' k : ℕ, (k.factorial⁻¹ : ℂ) * (G^k) i j := by
  let L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => X i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let LC := L.toContinuousLinearMap
  have h := LC.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) G)
  rw [show NormedSpace.exp ℂ G = ∑' k : ℕ, (k.factorial⁻¹ : ℂ) • G^k from
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix (Fin N) (Fin N) ℂ)) G]
  exact h

theorem p878z_state_inside (N M : ℕ) (a b : Fin N → ℝ) (z i : Fin N) (t : ℝ) :
    jacobiState (N+M) (p878z_padA a) (p878z_padB b) t
      (fun j => if j = Fin.castAdd M z then 1 else 0) (Fin.castAdd M i) =
    jacobiState N a b t (fun j => if j=z then 1 else 0) i := by
  simp only [jacobiState,jacobiPropagator,Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,p878z_exp_entry]
  congr 1
  funext k
  rw [p878z_generator_power_inside]

theorem p878z_state_outside (N M : ℕ) (a b : Fin N → ℝ) (z : Fin N) (i : Fin M) (t : ℝ) :
    jacobiState (N+M) (p878z_padA a) (p878z_padB b) t
      (fun j => if j = Fin.castAdd M z then 1 else 0) (Fin.natAdd N i) = 0 := by
  simp only [jacobiState,jacobiPropagator,Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,p878z_exp_entry,p878z_generator_power_outside,tsum_zero]

theorem p878z_state_weighted (N M : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) (k : ℕ) :
    (∑ i : Fin (N+M), (i.val:ℝ)^k * Complex.normSq
      (jacobiState (N+M) (p878z_padA a) (p878z_padB b) t
        (fun j => if j = Fin.castAdd M z then 1 else 0) i)) =
    ∑ i : Fin N, (i.val:ℝ)^k * Complex.normSq
      (jacobiState N a b t (fun j => if j=z then 1 else 0) i) := by
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin N ⊕ Fin M ≃ Fin (N+M)),Fintype.sum_sum_type]
  simp [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,p878z_state_inside,p878z_state_outside]

theorem p878z_complexity_padding (N M : ℕ) (a b : Fin N → ℝ) (z : Fin N) :
    (fun t => krylovComplexityAt (N+M) (p878z_padA a) (p878z_padB b) t
      (fun j => if j=Fin.castAdd M z then 1 else 0)) =
    (fun t => krylovComplexityAt N a b t (fun j => if j=z then 1 else 0)) := by
  funext t
  simpa [krylovComplexityAt,krylovComplexity] using p878z_state_weighted N M a b z t 1

theorem p878z_variance_padding (N M : ℕ) (a b : Fin N → ℝ) (z : Fin N) :
    (fun t => krylovVarianceAt (N+M) (p878z_padA a) (p878z_padB b) t
      (fun j => if j=Fin.castAdd M z then 1 else 0)) =
    (fun t => krylovVarianceAt N a b t (fun j => if j=z then 1 else 0)) := by
  funext t
  have h1 := congrFun (p878z_complexity_padding N M a b z) t
  have h2 := p878z_state_weighted N M a b z t 2
  simp only [krylovVarianceAt,krylovVariance]
  change krylovSecondMomentAt _ _ _ _ _ - krylovComplexityAt _ _ _ _ _ ^ 2 =
    krylovSecondMomentAt _ _ _ _ _ - krylovComplexityAt _ _ _ _ _ ^ 2
  rw [h1]
  exact congrArg (fun x : ℝ => x - krylovComplexityAt N a b t (fun j => if j=z then 1 else 0)^2) h2

#print axioms p878z_padA_inside
#print axioms p878z_padB_inside
#print axioms p878z_generator_blocks
#print axioms p878z_generator_power_inside
#print axioms p878z_generator_power_outside
#print axioms p878z_exp_entry
#print axioms p878z_state_inside
#print axioms p878z_state_outside
#print axioms p878z_state_weighted
#print axioms p878z_complexity_padding
#print axioms p878z_variance_padding
end
end Lanzarini
