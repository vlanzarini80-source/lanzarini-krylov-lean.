import P85_6b_PhysicalTaylorRemainders
import P85_5e_PhysicalNormalizedDeficitLimit

open Filter Set Asymptotics
open scoped Topology

namespace Lanzarini

theorem p85_6c_local_nonzero (g : ℝ → ℝ) (b : ℝ) (m : ℕ)
    (hb : b ≠ 0)
    (hg : Tendsto (fun t => g t / t^m) (𝓝[≠] (0 : ℝ)) (𝓝 b)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t ≠ 0 := by
  have h := hg.eventually (isOpen_ne.mem_nhds hb)
  filter_upwards [h] with t ht
  intro hz
  exact ht (by simp [hz])

theorem p85_6c_general_quotient (f g : ℝ → ℝ) (a b : ℝ) (m n : ℕ)
    (hb : b ≠ 0)
    (hf : (fun t => f t - a*t^(m+n)) =O[𝓝 (0 : ℝ)] (fun t => t^(m+n+2)))
    (hg : (fun t => g t - b*t^m) =O[𝓝 (0 : ℝ)] (fun t => t^(m+2)))
    (hl : Tendsto (fun t => g t / t^m) (𝓝[≠] (0 : ℝ)) (𝓝 b)) :
    (fun t => f t / g t - (a/b)*t^n) =O[𝓝[≠] (0 : ℝ)] (fun t => t^(n+2)) := by
  have hn := p85_6c_local_nonzero g b m hb hl
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖b‖ / 2 < ‖g t / t^m‖ := by
    have hh : ‖b‖ / 2 < ‖b‖ := by
      have hp : 0 < ‖b‖ := norm_pos_iff.mpr hb
      linarith
    exact hl.norm.eventually (Ioi_mem_nhds hh)
  have hbound : (fun t : ℝ => t^m) =O[𝓝[≠] (0 : ℝ)] g := by
    apply IsBigO.of_bound (2 / ‖b‖)
    filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
    have htne : t ≠ 0 := by simpa using ht0
    have hp : 0 < ‖t^m‖ := norm_pos_iff.mpr (pow_ne_zero _ htne)
    have hbp : 0 < ‖b‖ := norm_pos_iff.mpr hb
    rw [norm_div, lt_div_iff₀ hp] at ht
    apply le_of_lt
    rw [div_mul_eq_mul_div, lt_div_iff₀ hbp]
    linarith
  have hinv := hbound.inv_rev (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := by simpa using ht
    intro hz
    exact False.elim (pow_ne_zero m htne hz))
  have hfp := hf.mono (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hgp := hg.mono (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hmul := (isBigO_refl (fun t : ℝ => t^n) (𝓝[≠] (0 : ℝ))).mul hgp
  have hmul' : (fun t : ℝ => t^n * (g t - b*t^m)) =O[𝓝[≠] (0 : ℝ)]
      (fun t => t^(m+n+2)) := by
    apply hmul.congr_right
    intro t
    rw [← pow_add]
    congr 1
    omega
  have hnum := hfp.sub (hmul'.const_mul_left (a/b))
  have hres := hnum.mul hinv
  apply hres.congr'
  · filter_upwards [hn] with t ht
    field_simp [hb, ht] <;> ring
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := by simpa using ht
    rw [show m+n+2 = m+(n+2) by omega, pow_add]
    field_simp [pow_ne_zero m htne] <;> ring

theorem p85_6c_physical_denominator_nonzero (p q r delta : ℝ) (hp : p ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), 4*p^2*p84_4c1_V p q r 0 0 delta t ≠ 0 := by
  have hv := p85_5c_physical_variance_limit p q r 0 0 delta
  have hn := p85_6c_local_nonzero _ (p^2) 2 (pow_ne_zero 2 hp) hv
  filter_upwards [hn] with t ht
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp)) ht

theorem p85_6c_physical_normalized_remainder (p q r delta : ℝ) (hp : p ≠ 0) :
    (fun t => p85_5e_normalizedDeficit p q r delta t -
      (q^2*(4*(r^2-3*q^2+3*p^2)^2+r^2*delta^2)/576)*t^6)
      =O[𝓝[≠] (0 : ℝ)] (fun t : ℝ => t^8) := by
  let a : ℝ := p^4*q^2*(4*(r^2-3*q^2+3*p^2)^2+r^2*delta^2)/144
  have h := p85_6c_general_quotient
    (p84_4c2_D p q r 0 0 delta) (p84_4c1_V p q r 0 0 delta)
    a (p^2) 2 6 (pow_ne_zero 2 hp)
    (p85_6b_deficit_remainder p q r delta)
    (p85_6b_variance_remainder p q r 0 0 delta)
    (p85_5c_physical_variance_limit p q r 0 0 delta)
  have hh := h.const_mul_left (1/(4*p^2))
  apply hh.congr_left
  intro t
  unfold p85_5e_normalizedDeficit a
  by_cases hv : p84_4c1_V p q r 0 0 delta t = 0
  · simp [hv]
    field_simp [hp] <;> ring
  · field_simp [hp, hv] <;> ring

#print axioms p85_6c_local_nonzero
#print axioms p85_6c_general_quotient
#print axioms p85_6c_physical_denominator_nonzero
#print axioms p85_6c_physical_normalized_remainder

end Lanzarini
