import P87_8za_PhysicalScalarCoefficients
import P87_8zb_Series
open scoped BigOperators
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 200000

def p878zb_Q (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) : ℝ :=
  let ψ := jacobiState N a b t (fun j => if j=z then 1 else 0);
  -(∑ i : Fin N, ∑ j : Fin N, (((i.val:ℂ)+j.val)/2 * jacobiComplex N a b i j) *
    (star (ψ i) * ψ j)).re

theorem p878zb_amp (N : ℕ) (a b : Fin N → ℝ) (i z : Fin N) (k : ℕ) :
    p878z_ampCoeff N a b i z k =
      ((-Complex.I)^k/(k.factorial:ℂ))*(jacobiComplex N a b ^ k) i z := by
  simp only [p878z_ampCoeff,jacobiEvolutionGenerator,Complex.ofReal_one,
    neg_mul,one_mul,smul_pow,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem p878zb_conv (f g : ℕ → ℂ) (hf : Summable f) (hg : Summable g) :
    HasSum (fun r : ℕ => ∑ k ∈ Finset.range (r+1), f k * g (r-k))
      ((∑' k, f k)*(∑' k, g k)) := by
  have hp : Summable (fun x : ℕ × ℕ => f x.1 * g x.2) := (hf.norm.mul_norm hg.norm).of_norm
  rw [hf.tsum_mul_tsum_eq_tsum_sum_range hg hp]
  exact (summable_sum_mul_range_of_summable_mul (f:=f) (g:=g) hp).hasSum

theorem p878zb_product (N : ℕ) (a b : Fin N → ℝ) (i j z : Fin N) (t : ℝ) :
    HasSum (fun r : ℕ => ∑ k ∈ Finset.range (r+1),
      star ((t:ℂ)^k*p878z_ampCoeff N a b i z k) *
        ((t:ℂ)^(r-k)*p878z_ampCoeff N a b j z (r-k)))
      (star (jacobiState N a b t (fun l => if l=z then 1 else 0) i) *
        jacobiState N a b t (fun l => if l=z then 1 else 0) j) := by
  rw [p878z_state_series,p878z_state_series,tsum_star]
  exact p878zb_conv (fun k : ℕ => star ((t:ℂ)^k*p878z_ampCoeff N a b i z k))
    (fun k : ℕ => (t:ℂ)^k*p878z_ampCoeff N a b j z k) (p878z_amp_coeff_summable N a b i z t).star
    (p878z_amp_coeff_summable N a b j z t)

theorem p878zb_Q_series (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) :
    HasSum (fun r : ℕ => p878za_scalarTaylorCoefficient N a b z r*t^r)
      (p878zb_Q N a b z t) := by
  have h := hasSum_sum (s:=Finset.univ) (fun i _ =>
    hasSum_sum (s:=Finset.univ) (fun j _ =>
      (p878zb_product N a b i j z t).mul_left
        ((((i.val:ℂ)+j.val)/2) * jacobiComplex N a b i j)))
  apply ((Complex.reCLM.hasSum h).neg).congr_fun
  intro r
  simp only [p878za_scalarTaylorCoefficient,Complex.reCLM_apply,neg_mul]
  have hh (x : ℂ) : x.re * t^r = (x*(t:ℂ)^r).re := by
    rw [←Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hh]
  apply congrArg Neg.neg
  apply congrArg Complex.re
  simp only [Finset.mul_sum,Finset.sum_mul]
  have swap (F : Fin N → Fin N → ℕ → ℂ) :
      (∑ i, ∑ j, ∑ k ∈ Finset.range (r+1), F i j k) =
        ∑ k ∈ Finset.range (r+1), ∑ i, ∑ j, F i j k := by
    rw [Finset.sum_comm (s:=Finset.range (r+1))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [swap]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : (t:ℂ)^r = (t:ℂ)^k * (t:ℂ)^(r-k) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  simp only [p878zb_amp,star_mul,star_pow,Complex.star_def,Complex.conj_ofReal,he]
  ring

theorem p878zb_Q_deriv (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    p878za_scalarTaylorCoefficient N a b z r =
      iteratedDeriv r (p878zb_Q N a b z) 0 / (r.factorial:ℝ) :=
  p878zb_series_deriv _ _ (p878zb_Q_series N a b z) r
#print axioms p878zb_amp
#print axioms p878zb_conv
#print axioms p878zb_product
#print axioms p878zb_Q_series
#print axioms p878zb_Q_deriv
end
end Lanzarini
