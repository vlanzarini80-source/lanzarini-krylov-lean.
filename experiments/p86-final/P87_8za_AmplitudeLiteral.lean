import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

-- In PUBLIC_FINAL, δ_n ψ_j denotes the defect-dependent PART of the
-- amplitude, not literal multiplication of the full amplitude. A
-- continuous amplitude starting at 1 cannot obey that literal estimate.

theorem p878za_nonzero_initial_not_vanishing (f : ℝ → ℂ) (d : ℝ) (p : ℕ)
    (hf : ContinuousAt f 0) (h0 : f 0 = 1) (hd : d ≠ 0) (hp : 0 < p) :
    ¬ ((fun t : ℝ => (d : ℂ)*f t) =O[𝓝 0] (fun t : ℝ => t^p)) := by
  intro h
  obtain ⟨C,_,hC⟩ := h.exists_pos
  have he := hC.bound
  have hh := he.self_of_nhds
  have hh' : ‖(d:ℂ)‖ ≤ 0 := by simpa [h0,show p ≠ 0 by omega] using hh
  exact hd (by exact_mod_cast norm_eq_zero.mp (le_antisymm hh' (norm_nonneg _)))

#print axioms p878za_nonzero_initial_not_vanishing
end
end Lanzarini
