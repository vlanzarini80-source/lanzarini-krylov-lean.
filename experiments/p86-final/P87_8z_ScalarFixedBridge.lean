import P87_8y_FixedScalarFactor
import Mathlib.Tactic
open Filter Asymptotics
open scoped Topology
namespace Lanzarini

-- The physical Gram scalar is the real imaginary component of a complex pairing.
-- No uniform bound as the fixed nonzero defect tends to zero is asserted.
theorem p878z_scalar_fixed_real (Q : ℝ → ℝ) (d : ℝ) (hd : d≠0) (m : ℕ)
    (h : (fun t : ℝ => (Q t:ℂ)) =O[𝓝 0] (fun t : ℝ => t^(2*m))) :
    Q =O[𝓝 0] (fun t : ℝ => d*t^(2*m)) := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  have hr : Q =O[𝓝 0] (fun t : ℝ => t^(2*m)) := by
    apply IsBigO.of_bound C
    filter_upwards [hb.bound] with t ht
    simpa only [Complex.norm_real] using ht
  exact p878y_fixed_scalar_factor_real Q d hd _ hr

-- With m>=3 the square is strictly subleading relative to the Gram order.
theorem p878z_scalar_square_subleading (Q : ℝ → ℝ) (m : ℕ) (hm : 3≤m)
    (h : (fun t : ℝ => (Q t)^2) =O[𝓝 0] (fun t : ℝ => t^(4*m))) :
    (fun t : ℝ => (Q t)^2) =o[𝓝 0] (fun t : ℝ => t^(2*m+2)) := by
  exact h.trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (show 2*m+2<4*m by omega))

#print axioms p878z_scalar_fixed_real
#print axioms p878z_scalar_square_subleading
end Lanzarini
