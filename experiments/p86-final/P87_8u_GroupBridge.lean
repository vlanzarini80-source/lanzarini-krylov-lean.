/- P87.8u candidate. NOT compiled, NOT a certification.
   Reuses the existing graph-series/group identification and finite-prefix
   bridge; does not assert existence of a unitary group. -/
import P87_8_PhysicalTheoremBridge
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

def p878u_groupMoment (a b : ℕ → ℝ)
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2) (j : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n:ℝ)^j * ‖U t (p871_powerL2 a b 0) n‖^2

def p878u_groupDeficit (a b : ℕ → ℝ)
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2) (t : ℝ) : ℝ :=
  1 - (deriv (p878u_groupMoment a b U 1) t)^2 /
    (4*(b 1)^2*(p878u_groupMoment a b U 2 t -
      (p878u_groupMoment a b U 1 t)^2))

theorem p878u_groupMoment_eq (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (h0 : ∀ x, U 0 x = x)
    (hadd : ∀ r s x, U (r+s) x = U r (U s x))
    (hgen : ∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val = x ∧
        y = (-Complex.I) • (p871_minimal a b).closure v)
    (j : ℕ) (t : ℝ) (ht : 3*C*|t| < 1) :
    p877_moment a b j t = p878u_groupMoment a b U j t := by
  unfold p877_moment p878u_groupMoment
  rw [p875_group_identification a b C hC ha hb hp U h0 hadd hgen t ht]

theorem p878u_groupDeficit_eventually (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (h0 : ∀ x, U 0 x = x)
    (hadd : ∀ r s x, U (r+s) x = U r (U s x))
    (hgen : ∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val = x ∧
        y = (-Complex.I) • (p871_minimal a b).closure v) :
    p878_deficit a b =ᶠ[𝓝 0] p878u_groupDeficit a b U := by
  let I : Set ℝ := {t | 3*C*|t| < 1}
  have ho : IsOpen I := isOpen_lt (continuous_const.mul continuous_abs) continuous_const
  have hzero : (0:ℝ) ∈ I := by simp [I]
  have hEq (j : ℕ) (t : ℝ) (ht : t ∈ I) :
      p877_moment a b j t = p878u_groupMoment a b U j t :=
    p878u_groupMoment_eq a b C hC ha hb hp U h0 hadd hgen j t ht
  filter_upwards [ho.mem_nhds hzero] with t ht
  have hK : p877_moment a b 1 =ᶠ[𝓝 t] p878u_groupMoment a b U 1 := by
    filter_upwards [ho.mem_nhds ht] with r hr
    exact hEq 1 r hr
  have hd := hK.deriv_eq
  unfold p878_deficit p878_variance p878u_groupDeficit
  rw [hd, hEq 1 t ht, hEq 2 t ht]

-- Eliminate auxiliary cut size, initial index and local radii.
theorem p878u_local81 (r : ℕ) (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (ha0 : ∀ j ≤ r+2, a j = a 0) (hw : ∀ l < r, p878_omega b l = 0) :
    (fun t => p878_deficit a b t - p878_paperCoefficient a b r*t^(2*r+6))
      =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8)) := by
  let R : ℝ := 1/(6*C)
  let S : ℝ := R/2
  have hR : 0 < R := by dsimp [R]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hSR : S < R := by dsimp [S]; linarith
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    have h : 3*C*R = 1/2 := by
      dsimp [R]
      field_simp [hC.ne'] <;> ring
    rw [h]
    norm_num
  exact p878_semi_theorem81 (r+5) r (by omega) a b ⟨0,by omega⟩ rfl
    C R S hC hR hS hSR hCR ha hb hp ha0 hw

theorem p878u_local91 (r : ℕ) (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
    (p878_deficit a b =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) ↔
      (∀ j ≤ r+3, a j = a 0) ∧ (∀ l ≤ r, p878_omega b l = 0) := by
  let R : ℝ := 1/(6*C)
  let S : ℝ := R/2
  have hR : 0 < R := by dsimp [R]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hSR : S < R := by dsimp [S]; linarith
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    have h : 3*C*R = 1/2 := by
      dsimp [R]
      field_simp [hC.ne'] <;> ring
    rw [h]
    norm_num
  exact p878_semi_theorem91 (r+5) r (by omega) a b ⟨0,by omega⟩ rfl
    C R S hC hR hS hSR hCR ha hb hp

-- Transfer the local conclusions to any group satisfying the certified
-- generator identification hypotheses. Existence of this group is separate.
theorem p878u_group81 (r : ℕ) (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (h0 : ∀ x, U 0 x = x)
    (hadd : ∀ r s x, U (r+s) x = U r (U s x))
    (hgen : ∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val = x ∧
        y = (-Complex.I) • (p871_minimal a b).closure v)
    (ha0 : ∀ j ≤ r+2, a j = a 0) (hw : ∀ l < r, p878_omega b l = 0) :
    (fun t => p878u_groupDeficit a b U t -
      p878_paperCoefficient a b r*t^(2*r+6))
      =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8)) := by
  have he := p878u_groupDeficit_eventually a b C hC ha hb hp U h0 hadd hgen
  have hf := p878u_local81 r a b C hC ha hb hp ha0 hw
  apply hf.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  rw [ht]

theorem p878u_group91 (r : ℕ) (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (h0 : ∀ x, U 0 x = x)
    (hadd : ∀ r s x, U (r+s) x = U r (U s x))
    (hgen : ∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val = x ∧
        y = (-Complex.I) • (p871_minimal a b).closure v) :
    (p878u_groupDeficit a b U =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) ↔
      (∀ j ≤ r+3, a j = a 0) ∧ (∀ l ≤ r, p878_omega b l = 0) := by
  have he : p878_deficit a b =ᶠ[𝓝[≠] 0] p878u_groupDeficit a b U :=
    (p878u_groupDeficit_eventually a b C hC ha hb hp U h0 hadd hgen).filter_mono
      nhdsWithin_le_nhds
  have hf := p878u_local91 r a b C hC ha hb hp
  constructor
  · intro h
    exact hf.mp (h.congr' he.symm Filter.EventuallyEq.rfl)
  · intro h
    exact (hf.mpr h).congr' he Filter.EventuallyEq.rfl

#print axioms p878u_groupMoment_eq
#print axioms p878u_groupDeficit_eventually
#print axioms p878u_local81
#print axioms p878u_local91
#print axioms p878u_group81
#print axioms p878u_group91
end
end Lanzarini
