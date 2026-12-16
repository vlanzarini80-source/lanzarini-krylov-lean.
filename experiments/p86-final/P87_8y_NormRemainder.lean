import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Filter Asymptotics
open scoped Topology
namespace Lanzarini

-- Taking a modulus preserves the order of the remainder without a nonzero leading term.
theorem p878y_norm_critical_remainder (W : ℝ → ℂ) (c : ℂ) (k l : ℕ)
    (h : (fun t : ℝ => W t - c * (t : ℂ)^k) =O[𝓝 0] (fun t : ℝ => t^l)) :
    (fun t : ℝ => ‖W t‖ - ‖c‖ * |t|^k) =O[𝓝 0] (fun t : ℝ => t^l) := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  apply IsBigO.of_bound C
  filter_upwards [hb.bound] with t ht
  have hn : ‖c * (t : ℂ)^k‖ = ‖c‖ * |t|^k := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [← hn]
  rw [Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le (W t) (c*(t : ℂ)^k)).trans ht

#print axioms p878y_norm_critical_remainder
end Lanzarini
