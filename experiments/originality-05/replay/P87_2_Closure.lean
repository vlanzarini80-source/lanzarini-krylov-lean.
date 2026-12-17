import P87_2_Adjoint
open scoped InnerProductSpace ENNReal
namespace Lanzarini
noncomputable section

theorem p872_minimal_closable (a b : ℕ → ℝ) : (p871_minimal a b).IsClosable := by
  have hd : Dense (↑(p871_minimal a b).domain : Set p871_L2) := p872_dense_domain
  have hc : (p871_minimal a b).adjoint.IsClosed := LinearPMap.adjoint_isClosed hd
  have hl : p871_minimal a b ≤ (p871_minimal a b).adjoint :=
    (p872_minimal_symmetric a b).le_adjoint hd
  exact LinearPMap.isClosable_iff_exists_closed_extension.mpr ⟨_, hc, hl⟩

theorem p872_closure_le_adjoint (a b : ℕ → ℝ) :
    (p871_minimal a b).closure ≤ (p871_minimal a b).adjoint := by
  have hd : Dense (↑(p871_minimal a b).domain : Set p871_L2) := p872_dense_domain
  apply LinearPMap.le_of_le_graph
  rw [← (p872_minimal_closable a b).graph_closure_eq_closure_graph]
  exact Submodule.topologicalClosure_minimal _
    (LinearPMap.le_graph_of_le ((p872_minimal_symmetric a b).le_adjoint hd))
    (LinearPMap.adjoint_isClosed hd)

#print axioms p872_minimal_closable
#print axioms p872_closure_le_adjoint
end
end Lanzarini
