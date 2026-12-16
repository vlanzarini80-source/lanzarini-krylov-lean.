import P87_8v_UnitaryGroup
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878v_group_core_derivative (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU : ∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k) = p873_series a b (t:ℂ) k)
    (x : (p871_minimal a b).domain) :
    HasDerivAt (fun t : ℝ => U t x.val) ((-Complex.I) • p871_minimal a b x) 0 := by
  let T := p871_minimal a b
  let S := Submodule.span ℂ (Set.range (p871_powerL2 a b))
  have hs : S = T.domain := p878v_cyclic_span_eq_domain a b hp
  have hx : x.val ∈ S := hs.symm ▸ x.property
  have h (z : p871_L2) (hz : z ∈ S) :
      ∀ hd : z ∈ T.domain, HasDerivAt (fun t : ℝ => U t z)
        ((-Complex.I) • T ⟨z,hd⟩) 0 := by
    apply Submodule.span_induction (p:=fun z _ => ∀ hd : z ∈ T.domain,
      HasDerivAt (fun t : ℝ => U t z) ((-Complex.I) • T ⟨z,hd⟩) 0) _ _ _ _ hz
    · rintro z ⟨k,rfl⟩ hd
      have h := p878v_shiftedSeries_derivReal a b C hC ha hb k 0 (by simp)
      rw [Complex.ofReal_zero,p874_series_zero] at h
      rw [show T ⟨p871_powerL2 a b k,hd⟩ = p871_powerL2 a b (k+1) from p871_power_step a b k]
      apply h.congr_of_eventuallyEq
      have ho : IsOpen {t : ℝ | 3*C*|t| < 1} :=
        isOpen_lt (continuous_const.mul continuous_abs) continuous_const
      filter_upwards [ho.mem_nhds (show (0:ℝ) ∈ {t : ℝ | 3*C*|t| < 1} by simp)] with t ht
      exact hU t k ht
    · intro hd
      have he : T ⟨0,hd⟩ = 0 := T.toFun.map_zero
      rw [he,smul_zero]
      simpa using (hasDerivAt_const (0:ℝ) (0:p871_L2))
    · intro z w hz hw hz' hw' hzw
      have hzD : z ∈ T.domain := hs ▸ hz
      have hwD : w ∈ T.domain := hs ▸ hw
      have he : T ⟨z+w,hzw⟩ = T ⟨z,hzD⟩ + T ⟨w,hwD⟩ :=
        T.toFun.map_add ⟨z,hzD⟩ ⟨w,hwD⟩
      rw [he,smul_add]
      simpa only [map_add] using (hz' hzD).add (hw' hwD)
    · intro c z hz hz' hcz
      have hzD : z ∈ T.domain := hs ▸ hz
      have he : T ⟨c • z,hcz⟩ = c • T ⟨z,hzD⟩ :=
        T.toFun.map_smul c ⟨z,hzD⟩
      rw [he,smul_comm (-Complex.I) c]
      simpa only [map_smul] using (hz' hzD).const_smul c
  exact h x.val hx x.property

theorem p878v_group_core_derivative_at (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hadd : ∀ t r x, U (t+r) x = U t (U r x))
    (hU : ∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k) = p873_series a b (t:ℂ) k)
    (x : (p871_minimal a b).domain) (t : ℝ) :
    HasDerivAt (fun r : ℝ => U r x.val)
      (U t ((-Complex.I) • p871_minimal a b x)) t := by
  have h0 := p878v_group_core_derivative a b C hC ha hb hp U hU x
  rw [hasDerivAt_iff_tendsto_slope_zero] at h0 ⊢
  let L := (U t).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hh := (L.continuous.tendsto ((-Complex.I) • p871_minimal a b x)).comp h0
  have he : (fun r : ℝ => r⁻¹ • (U (t+r) x.val-U t x.val)) =
      L ∘ (fun r : ℝ => r⁻¹ • (U (0+r) x.val-U 0 x.val)) := by
    funext r
    rw [Function.comp_apply,map_smul,map_sub]
    change r⁻¹ • (U (t+r) x.val-U t x.val) =
      r⁻¹ • (U t (U (0+r) x.val)-U t (U 0 x.val))
    rw [zero_add,← hadd,← hadd,add_zero]
  rw [he]
  exact hh

#print axioms p878v_group_core_derivative
#print axioms p878v_group_core_derivative_at
end
end Lanzarini
