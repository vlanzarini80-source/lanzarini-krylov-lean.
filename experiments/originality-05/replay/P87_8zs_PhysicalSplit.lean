import P87_8zs_WeightedCount
import P87_8zr_FiniteCoeff
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem p878zs_hermitian {N : ℕ} (a : Fin N → ℝ) :
    (p878zr_jacobi a (fun _ => 1)).conjTranspose = p878zr_jacobi a (fun _ => 1) := by
  ext i j
  change star (p878zr_jacobi a (fun _ => 1) j i) = _
  by_cases he : i=j
  · subst j
    simp [p878zr_jacobi,Complex.star_def]
  · have he' : j≠i := Ne.symm he
    by_cases h1 : i.val+1=j.val
    · have h2 : ¬ j.val+1=i.val := by omega
      simp [p878zr_jacobi,he,he',h1,h2]
    · by_cases h2 : j.val+1=i.val
      · simp [p878zr_jacobi,he,he',h1,h2]
      · simp [p878zr_jacobi,he,he',h1,h2]

theorem p878zs_star_power {N : ℕ} (a : Fin N → ℝ) (k : ℕ) (i z : Fin N) :
    star (((p878zr_jacobi a (fun _ => 1))^k) i z) =
      ((p878zr_jacobi a (fun _ => 1))^k) z i := by
  change ((p878zr_jacobi a (fun _ => 1))^k).conjTranspose z i = _
  rw [Matrix.conjTranspose_pow,p878zs_hermitian]

theorem p878zs_K_split {N : ℕ} (a : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    p878zr_Kcoeff N a (fun _ => 1) z r =
      (∑ k ∈ Finset.range (r+1), p878zr_phase k (r-k) *
       p878zs_weightedPower a (r-k) k (fun i => (i.val:ℂ)) z).re := by
  unfold p878zr_Kcoeff p878zs_weightedPower p878zr_U
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [p878zs_star_power]
  ring

theorem p878zs_Q_split_inner {N : ℕ} (a : Fin N → ℝ) (z : Fin N) (k l : ℕ)
    (φ : ℂ) :
    (∑ i : Fin N, ∑ j : Fin N,
    (((i.val:ℂ)+(j.val:ℂ))/2*φ)*
      (star ((p878zr_jacobi a (fun _ => 1)^k) i z)*p878zr_jacobi a (fun _ => 1) i j *
        ((p878zr_jacobi a (fun _ => 1)^(l)) j z))) =
     φ * (p878zs_weightedPower a (l+1) k (fun i => (i.val:ℂ)) z +
          p878zs_weightedPower a l (k+1) (fun i => (i.val:ℂ)) z) / 2 := by
  let A := p878zr_jacobi a (fun _ => 1)
  let f : Fin N → Fin N → ℂ := fun i j => (A^k) z i*A i j*(A^l) j z
  have he : (∑ i : Fin N, ∑ j : Fin N,
      (((i.val:ℂ)+(j.val:ℂ))/2*φ)*
      (star ((A^k) i z)*A i j*(A^l) j z)) =
        ∑ i : Fin N, ∑ j : Fin N, (φ/2)*((i.val:ℂ)*f i j+(j.val:ℂ)*f i j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [A,f]
    rw [p878zs_star_power]
    ring
  change _ = _
  rw [he]
  simp only [←Finset.mul_sum,Finset.sum_add_distrib]
  have hi : (∑ i : Fin N, ∑ j : Fin N, (i.val:ℂ)*f i j) =
      p878zs_weightedPower a (l+1) k (fun i => (i.val:ℂ)) z := by
    unfold p878zs_weightedPower
    change _ = ∑ i : Fin N, _ * ((A^k) z i * (A^(l+1)) i z)
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ',Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    ring
  have hj : (∑ i : Fin N, ∑ j : Fin N, (j.val:ℂ)*f i j) =
      p878zs_weightedPower a l (k+1) (fun i => (i.val:ℂ)) z := by
    unfold p878zs_weightedPower
    change _ = ∑ j : Fin N, _ * ((A^(k+1)) z j * (A^l) j z)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  simp only [←Finset.mul_sum] at hi
  rw [hi,hj]
  ring

theorem p878zs_Q_split {N : ℕ} (a : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    p878zr_Qcoeff N a (fun _ => 1) z r =
      -(∑ k ∈ Finset.range (r+1), p878zr_phase k (r-k) *
        (p878zs_weightedPower a (r-k+1) k (fun i => (i.val:ℂ)) z +
         p878zs_weightedPower a (r-k) (k+1) (fun i => (i.val:ℂ)) z) / 2).re := by
  unfold p878zr_Qcoeff
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  exact p878zs_Q_split_inner a z k (r-k) _

end
end Lanzarini
