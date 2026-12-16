import P87_8za_AmplitudeLiteral
import P87_8z_PhysicalDefectAmplitude
open Filter Asymptotics
open scoped Topology Matrix.Norms.Operator
namespace Lanzarini
noncomputable section

-- Even the punctured-neighbourhood reading cannot mean δ times the full amplitude.
theorem p878za_nonzero_initial_not_vanishing_punctured (f : ℝ → ℂ) (d : ℝ) (p : ℕ)
    (hf : ContinuousAt f 0) (h0 : f 0 = 1) (hd : d ≠ 0) (hp : 0 < p) :
    ¬ ((fun t : ℝ => (d : ℂ)*f t) =O[𝓝[≠] 0] (fun t : ℝ => t^p)) := by
  intro h
  obtain ⟨C,_,hC⟩ := h.exists_pos
  have hleft : Tendsto (fun t : ℝ => ‖(d:ℂ)*f t‖) (𝓝[≠] 0) (𝓝 ‖(d:ℂ)*f 0‖) :=
    ((continuousAt_const.mul hf).norm).tendsto.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun t : ℝ => C*‖t^p‖) (𝓝[≠] 0) (𝓝 (C*‖(0:ℝ)^p‖)) :=
    ((continuousAt_const.mul (continuousAt_id.pow p).norm).tendsto).mono_left nhdsWithin_le_nhds
  have he := le_of_tendsto_of_tendsto hleft hright hC.bound
  have hh : ‖(d:ℂ)‖ ≤ 0 := by simpa [h0,show p ≠ 0 by omega] using he
  exact hd (by exact_mod_cast norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

-- At site zero the actual evolved basis vector has amplitude one initially.
theorem p878za_literal_defect_amplitude_false (N : ℕ) (a b : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (n : ℕ) (d : ℝ) (hd : d ≠ 0) :
    ¬ ((fun t : ℝ => (d:ℂ)*jacobiState N a b t (fun j => if j=z then 1 else 0) z)
      =O[𝓝[≠] 0] (fun t : ℝ => t^(2*n+1))) := by
  apply p878za_nonzero_initial_not_vanishing_punctured _ d (2*n+1) _ _ hd (by omega)
  · have hg : Continuous (jacobiEvolutionGenerator N a b) := by
      unfold jacobiEvolutionGenerator
      fun_prop
    have hexp : Continuous (jacobiPropagator N a b) := by
      unfold jacobiPropagator
      exact NormedSpace.exp_continuous.comp hg
    unfold jacobiState
    simp only [Matrix.mulVec,dotProduct]
    fun_prop
  · rw [jacobiState_zero]
    simp

#print axioms p878za_nonzero_initial_not_vanishing_punctured
#print axioms p878za_literal_defect_amplitude_false
end
end Lanzarini
