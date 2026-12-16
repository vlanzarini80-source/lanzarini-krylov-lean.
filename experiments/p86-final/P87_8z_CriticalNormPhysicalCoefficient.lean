import P87_8y_NormRemainder
import Mathlib.Tactic
open Filter Asymptotics
open scoped Topology
namespace Lanzarini

-- Algebraic norm of the physical critical coefficient, with free parameters.
theorem p878z_critical_coefficient_norm (r : ℕ) (b B w : ℝ)
    (hb : 0 ≤ b) (hB : 0 ≤ B) :
    ‖((-Complex.I)^(r+3) * (-2 * (b:ℂ) * (B:ℂ) * (w:ℂ))) /
      ((r+4).factorial : ℂ)‖ =
    2*b*B*|w|/((r+4).factorial:ℝ) := by
  simp only [norm_div,norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs]
  norm_num [abs_of_nonneg hb,abs_of_nonneg hB]

theorem p878z_critical_modulus_expansion (W : ℝ → ℂ) (r : ℕ) (b B w : ℝ)
    (hb : 0 ≤ b) (hB : 0 ≤ B)
    (h : (fun t : ℝ => W t -
      ((-Complex.I)^(r+3) * (-2 * (b:ℂ) * (B:ℂ) * (w:ℂ))) /
      ((r+4).factorial : ℂ) * (t:ℂ)^(r+4))
        =O[𝓝 0] (fun t : ℝ => t^(r+6))) :
    (fun t : ℝ => ‖W t‖ - (2*b*B*|w|/((r+4).factorial:ℝ))*|t|^(r+4))
      =O[𝓝 0] (fun t : ℝ => t^(r+6)) := by
  have hn := p878y_norm_critical_remainder W _ (r+4) (r+6) h
  rw [p878z_critical_coefficient_norm r b B w hb hB] at hn
  exact hn

#print axioms p878z_critical_coefficient_norm
#print axioms p878z_critical_modulus_expansion
end Lanzarini
