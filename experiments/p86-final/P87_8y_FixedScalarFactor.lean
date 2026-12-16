import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Filter Asymptotics
open scoped Topology
namespace Lanzarini

-- A first actual defect is fixed and nonzero. This is not a uniform-in-defect bound.
theorem p878y_fixed_scalar_factor (Q : ℝ → ℂ) (d : ℝ) (hd : d ≠ 0) (k : ℕ)
    (hQ : Q =O[𝓝 0] (fun t : ℝ => t^k)) :
    Q =O[𝓝 0] (fun t : ℝ => d*t^k) := by
  obtain ⟨C,hC,hb⟩ := hQ.exists_pos
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  apply IsBigO.of_bound (C / ‖d‖)
  filter_upwards [hb.bound] with t ht
  change ‖Q t‖ ≤ C / ‖d‖ * ‖d*t^k‖
  rw [norm_mul]
  calc
    ‖Q t‖ ≤ C * ‖t^k‖ := ht
    _ = C / ‖d‖ * (‖d‖*‖t^k‖) := by field_simp [hn.ne']

-- The real scalar version used by the Gram residual.
theorem p878y_fixed_scalar_factor_real (Q : ℝ → ℝ) (d : ℝ) (hd : d ≠ 0) (k : ℕ)
    (hQ : Q =O[𝓝 0] (fun t : ℝ => t^k)) :
    Q =O[𝓝 0] (fun t : ℝ => d*t^k) := by
  obtain ⟨C,hC,hb⟩ := hQ.exists_pos
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  apply IsBigO.of_bound (C / ‖d‖)
  filter_upwards [hb.bound] with t ht
  change ‖Q t‖ ≤ C / ‖d‖ * ‖d*t^k‖
  rw [norm_mul]
  calc
    ‖Q t‖ ≤ C * ‖t^k‖ := ht
    _ = C / ‖d‖ * (‖d‖*‖t^k‖) := by field_simp [hn.ne']

#print axioms p878y_fixed_scalar_factor
#print axioms p878y_fixed_scalar_factor_real
end Lanzarini
