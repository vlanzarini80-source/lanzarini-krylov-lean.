import P87_8zb_Q
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 600000
variable {N : ℕ}

theorem p878zb_inner (a b : Fin N → ℝ) (ψ : Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, (((i.val:ℂ)+j.val)/2 * jacobiComplex N a b i j) *
      (star (ψ i) * ψ j)).re =
    (jacobiInner ((krylovNumberOperator N).mulVec ψ)
      ((jacobiComplex N a b).mulVec ψ)).re := by
  let f (i j : Fin N) := (i.val:ℂ)*star (ψ i)*(jacobiComplex N a b i j * ψ j)
  have he (i j : Fin N) :
      (((i.val:ℂ)+j.val)/2 * jacobiComplex N a b i j) *
      (star (ψ i) * ψ j) = (f i j + star (f j i))/2 := by
    have hh : star (jacobiComplex N a b j i) = jacobiComplex N a b i j := by
      change (jacobiComplex N a b).conjTranspose i j = _
      rw [jacobiComplex_conjTranspose]
    simp only [f,star_mul,star_star,hh,star_natCast]
    ring
  have h : jacobiInner ((krylovNumberOperator N).mulVec ψ)
      ((jacobiComplex N a b).mulVec ψ) = ∑ i, ∑ j, f i j := by
    unfold jacobiInner krylovNumberOperator
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_diagonal]
    simp only [f,Matrix.mulVec,dotProduct,star_mul,star_natCast,
      Complex.ofReal_natCast,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [he,h,←Finset.sum_div,Finset.sum_add_distrib,←star_sum]
  rw [Finset.sum_comm (f:=fun i j => f j i)]
  generalize ∑ i, ∑ j, f i j = w
  simp [Complex.div_re,Complex.star_def]
  <;> ring

theorem p878zb_physical_deriv (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    p878za_scalarTaylorCoefficient N a b z r =
      iteratedDeriv r (fun t : ℝ =>
        let ψ := jacobiState N a b t (fun j => if j=z then 1 else 0);
        -(jacobiInner ((krylovNumberOperator N).mulVec ψ)
          ((jacobiComplex N a b).mulVec ψ)).re) 0 / (r.factorial:ℝ) := by
  rw [p878zb_Q_deriv]
  unfold p878zb_Q
  simp only [p878zb_inner]
#print axioms p878zb_inner
#print axioms p878zb_physical_deriv
end
end Lanzarini
