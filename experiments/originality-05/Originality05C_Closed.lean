import Originality05C_Semi
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem originality05C_pair_closed_term (N k l : ℕ)
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : ∀ i j, star (A i j)=A j i)
    (z i : Fin N) (u : Fin k → Fin N) (v : Fin l → Fin N) :
    star (p878y_pathTerm A z k i u) * p878y_pathTerm A z l i v =
      if p878y_pathVertices i u 0=z ∧ p878y_pathVertices i v 0=z then
        p878y_walkMonomial A
          (originality05C_join (p878y_pathVertices i v) (p878y_pathVertices i u) l k) (l+k)
      else 0 := by
  rw [p878y_pathTerm_monomial,p878y_pathTerm_monomial]
  by_cases hu : p878y_pathVertices i u 0=z <;>
    by_cases hv : p878y_pathVertices i v 0=z
  · simp only [hu,hv,if_true,and_self]
    rw [originality05C_join_monomial A hA _ _ l k (by simp [p878y_pathVertices])]
    ring
  · simp [hu,hv]
  · simp [hu,hv]
  · simp [hu,hv]

theorem originality05C_jacobi_entry_star (N : ℕ) (b : Fin N → ℝ) (i j : Fin N) :
    star (jacobiComplex N (fun _ => 0) b i j) =
      jacobiComplex N (fun _ => 0) b j i := by
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M j i)
    (jacobiComplex_conjTranspose N (fun _ => 0) b)
  exact h

theorem originality05C_semi_closed_leibniz (A β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : p878zl_admissible A β p878zk_flat b)
    (p M : ℕ) (z : Fin M) (hz : z.val=0) (hM : 2*p+1<M) :
    iteratedDeriv (2*p) (p878ze_K p878zk_flat b) 0 =
      (∑ k ∈ Finset.range (2*p+1), ∑ i : Fin M,
        (i.val:ℂ)* ((-1:ℂ)^(p+k) * ((2*p).choose k:ℂ)) *
        (∑ u : Fin k → Fin M, ∑ v : Fin (2*p-k) → Fin M,
          if p878y_pathVertices i u 0=z ∧ p878y_pathVertices i v 0=z then
            p878y_walkMonomial (jacobiComplex M (fun _ => 0) (p878_finB M b))
              (originality05C_join (p878y_pathVertices i v) (p878y_pathVertices i u) (2*p-k) k)
              (2*p-k+k)
          else 0)).re := by
  rw [originality05C_semi_walk_leibniz A β hβ b hb p M z hz hM]
  simp_rw [originality05C_pair_closed_term _ _ _ _
    (originality05C_jacobi_entry_star M (p878_finB M b))]

#print axioms originality05C_pair_closed_term
#print axioms originality05C_jacobi_entry_star
#print axioms originality05C_semi_closed_leibniz
end
end Lanzarini
