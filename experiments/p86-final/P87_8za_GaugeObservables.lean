import P87_8za_GaugeSeries
import P87_8v_PhysicalGroup
open Filter
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

-- All weighted real moments are identical throughout the common analytic
-- interval, not merely through a finite Taylor order.
theorem p878za_gauge_moment (a b : ℕ → ℝ) (d C : ℝ)
    (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) (t : ℝ)
    (ht : 3*(C+|d|)*|t| < 1) :
    p877_moment (fun n => a n+d) b j t = p877_moment a b j t := by
  unfold p877_moment
  simp_rw [p878za_gauge_probability a b d C hC ha hb t ht]

theorem p878za_gauge_deficit (a b : ℕ → ℝ) (d C : ℝ)
    (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    p878_deficit (fun n => a n+d) b =ᶠ[𝓝 0] p878_deficit a b := by
  let I : Set ℝ := {t | 3*(C+|d|)*|t| < 1}
  have ho : IsOpen I := isOpen_lt (continuous_const.mul continuous_abs) continuous_const
  have hzero : (0:ℝ) ∈ I := by simp [I]
  filter_upwards [ho.mem_nhds hzero] with t ht
  have hk : p877_moment (fun n => a n+d) b 1 =ᶠ[𝓝 t] p877_moment a b 1 := by
    filter_upwards [ho.mem_nhds ht] with r hr
    exact p878za_gauge_moment a b d C hC ha hb 1 r hr
  unfold p878_deficit p878_variance
  rw [hk.deriv_eq, p878za_gauge_moment a b d C hC ha hb 2 t ht,
    p878za_gauge_moment a b d C hC ha hb 1 t ht]

-- The certified physical unitary groups (arbitrary choices with their
-- actual generators) have gauge-equivalent local raw deficits.
theorem p878za_gauge_physical_deficit (a b : ℕ → ℝ) (d C : ℝ)
    (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hp : ∀ n, 0 < b (n+1))
    (U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU0 : ∀ x, U 0 x=x) (hV0 : ∀ x, V 0 x=x)
    (hUadd : ∀ r s x, U (r+s) x=U r (U s x))
    (hVadd : ∀ r s x, V (r+s) x=V r (V s x))
    (hUgen : ∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
        y=(-Complex.I) • (p871_minimal a b).closure v)
    (hVgen : ∀ x y : p871_L2, HasDerivAt (fun r : ℝ => V r x) y 0 ↔
      ∃ v : (p871_minimal (fun n => a n+d) b).closure.domain, v.val=x ∧
        y=(-Complex.I) • (p871_minimal (fun n => a n+d) b).closure v) :
    p878u_groupDeficit (fun n => a n+d) b V =ᶠ[𝓝 0] p878u_groupDeficit a b U := by
  have hC' : 0 < C+|d| := by positivity
  have hb' (j : ℕ) : |b j| ≤ (C+|d|)*((j:ℝ)+1) := by
    apply (hb j).trans
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg d)
  have heU := p878u_groupDeficit_eventually a b C hC ha hb hp U hU0 hUadd hUgen
  have heV := p878u_groupDeficit_eventually (fun n => a n+d) b (C+|d|) hC'
    (p878za_gauge_growth a C d ha hC.le) hb' hp V hV0 hVadd hVgen
  exact heV.symm.trans ((p878za_gauge_deficit a b d C hC ha hb).trans heU)

#print axioms p878za_gauge_moment
#print axioms p878za_gauge_deficit
#print axioms p878za_gauge_physical_deficit
end
end Lanzarini
