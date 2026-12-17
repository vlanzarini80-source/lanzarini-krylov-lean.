import P87_2_JacobiSelfAdjoint
open scoped InnerProductSpace ENNReal
namespace Lanzarini
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem p872_adjoint_antitone (T S : H →ₗ.[ℂ] H)
    (hd : Dense (↑T.domain : Set H)) (hle : T ≤ S) : S.adjoint ≤ T.adjoint := by
  have hdS : Dense (↑S.domain : Set H) := hd.mono (LinearPMap.domain_mono.monotone hle)
  apply LinearPMap.le_of_le_graph
  intro q hq
  obtain ⟨y,hy1,hy2⟩ := S.adjoint.mem_graph_iff.mp hq
  have hpair : ∀ x : T.domain, ⟪q.2,x.val⟫_ℂ = ⟪q.1,T x⟫_ℂ := by
    intro x
    have hx : (x.val, T x) ∈ S.graph := LinearPMap.le_graph_of_le hle (T.mem_graph_iff.mpr ⟨x,rfl,rfl⟩)
    obtain ⟨z,hz1,hz2⟩ := S.mem_graph_iff.mp hx
    have h := LinearPMap.adjoint_isFormalAdjoint hdS y z
    rw [hy2,hz1,hy1,hz2] at h
    exact h
  have h := p872_adjoint_of_pair T hd q.2 q.1 hpair
  exact h

theorem p872_closure_selfAdjoint_of_eq_adjoint (T : H →ₗ.[ℂ] H)
    (hd : Dense (↑T.domain : Set H)) (hc : T.IsClosable)
    (heq : T.closure = T.adjoint) : IsSelfAdjoint T.closure := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hdA : Dense (↑T.adjoint.domain : Set H) := by
    apply hd.mono
    rw [← heq]
    exact LinearPMap.domain_mono.monotone T.le_closure
  have h1 : T ≤ T.adjoint.adjoint :=
    (LinearPMap.adjoint_isFormalAdjoint hd).le_adjoint hdA
  have h2 : T.closure ≤ T.adjoint.adjoint := by
    apply LinearPMap.le_of_le_graph
    rw [← hc.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le h1)
      (LinearPMap.adjoint_isClosed hdA)
  apply le_antisymm
  · rw [heq]
    have hh := p872_adjoint_antitone T T.closure hd T.le_closure
    rw [heq] at hh
    exact hh
  · rw [heq]
    exact heq.symm ▸ h2

theorem p872_jacobi_closure_selfAdjoint (a b : ℕ → ℝ)
    (hb : ∀ n, 0 < b (n+1)) (hdiv : ¬ Summable (fun n => 1 / b (n+1))) :
    IsSelfAdjoint (p871_minimal a b).closure := by
  have hd : Dense (↑(p871_minimal a b).domain : Set p871_L2) := p872_dense_domain
  exact p872_closure_selfAdjoint_of_eq_adjoint (p871_minimal a b) hd
    (p872_minimal_closable a b) (p872_essentially_selfAdjoint a b hb hdiv)

#print axioms p872_jacobi_closure_selfAdjoint
#print axioms p872_adjoint_antitone
#print axioms p872_closure_selfAdjoint_of_eq_adjoint
end
end Lanzarini
