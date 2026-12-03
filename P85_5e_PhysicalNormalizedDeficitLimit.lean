import P85_5c_PhysicalVarianceLimit
import P85_5d_PhysicalEighthOrderDeficitLimit

open Filter Set
open scoped Topology

namespace Lanzarini

noncomputable def p85_5e_normalizedDeficit (p q r delta t : ℝ) : ℝ :=
  p84_4c2_D p q r 0 0 delta t /
    (4 * p^2 * p84_4c1_V p q r 0 0 delta t)

theorem p85_5e_quotient_identity (p q r delta t : ℝ) (ht : t ≠ 0) :
    p85_5e_normalizedDeficit p q r delta t / t^6 =
      (p84_4c2_D p q r 0 0 delta t / t^8) /
        (4 * p^2 * (p84_4c1_V p q r 0 0 delta t / t^2)) := by
  unfold p85_5e_normalizedDeficit
  by_cases hp : p = 0
  · simp [hp]
  by_cases hv : p84_4c1_V p q r 0 0 delta t = 0
  · simp [hv]
  field_simp [ht, hp, hv] <;> ring

theorem p85_5e_physical_normalized_limit (p q r delta : ℝ) (hp : p ≠ 0) :
    Tendsto (fun t : ℝ => p85_5e_normalizedDeficit p q r delta t / t^6)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (q^2 * (4 * (r^2 - 3*q^2 + 3*p^2)^2 + r^2 * delta^2) / 576)) := by
  have hF := p85_5d_physical_deficit_limit p q r delta
  have hV := p85_5c_physical_variance_limit p q r 0 0 delta
  have hden : Tendsto
      (fun t : ℝ => 4 * p^2 * (p84_4c1_V p q r 0 0 delta t / t^2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (4 * p^2 * p^2)) :=
    tendsto_const_nhds.mul hV
  have hn : (4 * p^2 * p^2 : ℝ) ≠ 0 := by positivity
  have h := hF.div hden hn
  have hc : (p^4 * q^2 * (4 * (r^2 - 3*q^2 + 3*p^2)^2 + r^2 * delta^2) / 144) /
      (4 * p^2 * p^2) =
      q^2 * (4 * (r^2 - 3*q^2 + 3*p^2)^2 + r^2 * delta^2) / 576 := by
    field_simp [hp] <;> ring
  rw [hc] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (p85_5e_quotient_identity p q r delta t (by simpa using ht)).symm

#print axioms p85_5e_quotient_identity
#print axioms p85_5e_physical_normalized_limit

end Lanzarini
