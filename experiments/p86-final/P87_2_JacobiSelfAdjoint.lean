import P87_2_Closure
import P87_2_Essential
open scoped InnerProductSpace ENNReal
namespace Lanzarini
noncomputable section

theorem p872_essentially_selfAdjoint (a b : ℕ → ℝ)
    (hb : ∀ n, 0 < b (n+1)) (hdiv : ¬ Summable (fun n => 1 / b (n+1))) :
    (p871_minimal a b).closure = (p871_minimal a b).adjoint := by
  have hd : Dense (↑(p871_minimal a b).domain : Set p871_L2) := p872_dense_domain
  have hplus (x : (p871_minimal a b).adjoint.domain)
      (hx : (p871_minimal a b).adjoint x = Complex.I • x.val) : x.val = 0 :=
    p872_adjoint_no_defect a b x Complex.I (by simp) hb hdiv hx
  have hminus (x : (p871_minimal a b).adjoint.domain)
      (hx : (p871_minimal a b).adjoint x = (-Complex.I) • x.val) : x.val = 0 :=
    p872_adjoint_no_defect a b x (-Complex.I) (by simp) hb hdiv hx
  exact le_antisymm (p872_closure_le_adjoint a b)
    (p872_adjoint_le_closure_of_no_defect (p871_minimal a b) hd
      (p872_minimal_closable a b) (p872_closure_le_adjoint a b) hplus hminus)

theorem p872_essentially_selfAdjoint_linear (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ n, 0 < b (n+1)) (hbound : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    (p871_minimal a b).closure = (p871_minimal a b).adjoint :=
  p872_essentially_selfAdjoint a b hb (p871_carleman_divergence b C hC hb hbound)

#print axioms p872_essentially_selfAdjoint
#print axioms p872_essentially_selfAdjoint_linear
end
end Lanzarini
