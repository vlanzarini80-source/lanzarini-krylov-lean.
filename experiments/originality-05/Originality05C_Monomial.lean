import Mathlib
namespace Lanzarini.Originality05C
open Finset
noncomputable section

def monomial {n : ℕ} (e : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, x i ^ e i

def monomialPartial {n : ℕ} (e : Fin n → ℕ) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  (e j:ℝ) * x j^(e j-1) * ∏ i ∈ univ.erase j, x i^e i

theorem monomial_line_deriv {n : ℕ} (e : Fin n → ℕ)
    (u v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => monomial e (fun i => u i+s*v i))
      (∑ j, monomialPartial e (fun i => u i+t*v i) j * v j) t := by
  have h (i : Fin n) : HasDerivAt (fun s : ℝ => (u i+s*v i)^(e i))
      ((e i:ℝ)*(u i+t*v i)^(e i-1)*v i) t := by
    have hh : HasDerivAt (fun s : ℝ => u i+s*v i) (v i) t := by
      convert (hasDerivAt_const t (u i)).add ((hasDerivAt_id t).mul_const (v i)) using 1
      simp
    exact hh.pow (e i)
  have he := HasDerivAt.fun_finset_prod (u := (univ : Finset (Fin n))) (fun i _ => h i)
  unfold monomial
  convert he using 1
  simp only [monomialPartial, smul_eq_mul]
  apply sum_congr rfl
  intro i hi
  ring

def pathPolynomial {ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → ℝ)
    (e : ι → Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ w ∈ s, c w * monomial (e w) x

def pathJacobian {ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → ℝ)
    (e : ι → Fin n → ℕ) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ w ∈ s, c w * monomialPartial (e w) x j

theorem pathPolynomial_line_deriv {ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → ℝ)
    (e : ι → Fin n → ℕ) (u v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun q => pathPolynomial s c e (fun i => u i+q*v i))
      (∑ j, pathJacobian s c e (fun i => u i+t*v i) j * v j) t := by
  have he := HasDerivAt.fun_sum (u:=s) (fun w _ => (monomial_line_deriv (e w) u v t).const_mul (c w))
  unfold pathPolynomial
  convert he using 1
  unfold pathJacobian
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro w hw
  ring

theorem pathJacobian_continuous {ι : Type*} {n : ℕ} (s : Finset ι) (c : ι → ℝ)
    (e : ι → Fin n → ℕ) (u v : Fin n → ℝ) (j : Fin n) :
    Continuous (fun t => pathJacobian s c e (fun i => u i+t*v i) j) := by
  unfold pathJacobian monomialPartial
  fun_prop

#print axioms monomial_line_deriv
#print axioms pathPolynomial_line_deriv
#print axioms pathJacobian_continuous
end
end Lanzarini.Originality05C
