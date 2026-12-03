
import P85_4opt3f2_CorrectedExactPolynomialEvaluation
import P85_5a_PhysicalSmoothness
import P85_5b_GeneralTaylorLimitBridge

open Filter Set
open scoped Topology

namespace Lanzarini

set_option maxHeartbeats 2000000
set_option maxRecDepth 1024

theorem p85_5d_deficit_lower_zeros
    (p q r delta : ℝ)
    (k : ℕ)
    (hk : k < 8) :
    iteratedDeriv k
      (p84_4c2_D p q r 0 0 delta) 0 = 0 := by
  interval_cases k
  · exact f2_F_base_0 p q r delta
  · exact f2_F_base_1 p q r delta
  · exact f2_F_base_2 p q r delta
  · exact f2_F_base_3 p q r delta
  · exact f2_F_base_4 p q r delta
  · exact f2_F_base_5 p q r delta
  · exact f2_F_base_6 p q r delta
  · exact f2_F_base_7 p q r delta


theorem p85_5d_deficit_eighth_jet_limit
    (p q r delta : ℝ) :
    Tendsto
      (fun t : ℝ =>
        p84_4c2_D p q r 0 0 delta t / t ^ 8)
      (𝓝[≠] (0 : ℝ))
      (𝓝
        (iteratedDeriv 8
          (p84_4c2_D p q r 0 0 delta) 0 /
            (Nat.factorial 8 : ℝ))) := by
  exact
    p85_5b_general_normalized_limit
      (p84_4c2_D p q r 0 0 delta)
      8
      (p85_5a_F_contDiff p q r 0 0 delta 8)
      (p85_5d_deficit_lower_zeros p q r delta)


theorem p85_5d_physical_deficit_limit
    (p q r delta : ℝ) :
    Tendsto
      (fun t : ℝ =>
        p84_4c2_D p q r 0 0 delta t / t ^ 8)
      (𝓝[≠] (0 : ℝ))
      (𝓝
        (p^4 * q^2 *
          (4 * (r^2 - 3*q^2 + 3*p^2)^2
            + r^2 * delta^2) / 144)) := by
  have h :=
    p85_5d_deficit_eighth_jet_limit
      p q r delta
  rw [f2_eighth_coefficient] at h
  exact h


#print axioms p85_5d_deficit_lower_zeros
#print axioms p85_5d_deficit_eighth_jet_limit
#print axioms p85_5d_physical_deficit_limit

end Lanzarini
