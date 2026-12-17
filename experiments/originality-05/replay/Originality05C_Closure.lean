import Originality05C_Tail
import Originality05C_Rows
import Originality05C_Secant
import Originality05C_Monomial
namespace Lanzarini.Originality05C
open Finset
noncomputable section

theorem polynomial_secant {ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → ℝ)
    (e : ι → Fin n → ℕ) (u v : Fin n → ℝ) :
    pathPolynomial s c e (fun i => u i+v i) - pathPolynomial s c e u =
      ∑ j, (∫ t in (0:ℝ)..1, pathJacobian s c e (fun i => u i+t*v i) j) * v j := by
  simpa using segment_secant n (fun t => pathPolynomial s c e (fun i => u i+t*v i))
    (fun j t => pathJacobian s c e (fun i => u i+t*v i) j) v
    (fun j => pathJacobian_continuous s c e u v j)
    (fun t => pathPolynomial_line_deriv s c e u v t)

theorem weighted_row_bound (T : ℝ) (L : ℕ → ℕ → ℝ) (p : ℕ)
    (h : ∀ j < p, |L p j| ≤ rowTerm T (p+1) (p-j)) :
    (∑ j ∈ range p, |L p j|) ≤ ∑ i ∈ range p, rowTerm T (p+1) (i+1) := by
  calc
    _ ≤ ∑ j ∈ range p, rowTerm T (p+1) (p-j) := sum_le_sum (fun j hj => h j (mem_range.mp hj))
    _ = _ := by
      rw [← sum_range_reflect]
      apply sum_congr rfl
      intro i hi
      have hh := mem_range.mp hi
      congr 1
      omega

-- Conditional closure: the entry estimate and the physical secant equations
-- are named premises, NOT axioms and NOT established here for the physical chain.
theorem weighted_triangular_stability (T β R : ℝ)
    (hT : 1 ≤ T) (hR : 1 < β*R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ) (x y : ℕ → ℝ) (L : ℕ → ℕ → ℝ),
      0 ≤ D →
      (∀ p, |y p| ≤ (β^2*((p+1:ℕ):ℝ)*(2*((p+1:ℕ):ℝ)-1)/(β*R)^(2*(p+1)))*D) →
      (∀ p j, j < p → |L p j| ≤ rowTerm T (p+1) (p-j)) →
      (∀ p, x p + ∑ j ∈ range p, L p j*x j = y p) →
      ∀ p, |x p| ≤ C*D := by
  obtain ⟨Y,hY,hy⟩ := forcing_uniform β R hR
  obtain ⟨N,hN⟩ := row_contraction T hT
  let B : ℕ → ℝ := fun p => ∑ i ∈ range p, rowTerm T (p+1) (i+1)
  have hB : ∀ p, 0 ≤ B p := by
    intro p
    dsimp [B,rowTerm]
    exact sum_nonneg (fun i _ => by positivity)
  have hTail : ∀ p ≥ N, B p ≤ 1/2 := by
    intro p hp
    simpa [B] using hN (p+1) (by omega)
  obtain ⟨C,hC,h⟩ := triangular_uniform B Y N hY hB hTail
  refine ⟨C,hC,?_⟩
  intro D x y L hD hy' hL heq
  exact h D x y L hD (fun p => (hy' p).trans (mul_le_mul_of_nonneg_right (hy (p+1)) hD))
    (fun p => weighted_row_bound T L p (hL p)) heq

#print axioms polynomial_secant
#print axioms weighted_row_bound
#print axioms weighted_triangular_stability
end
end Lanzarini.Originality05C
