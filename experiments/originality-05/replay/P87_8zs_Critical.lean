import P87_8zs_PhysicalBound
import P87_8zr_PhysicalCritical
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology

-- No residual hpath hypothesis: it is now supplied by the actual matrix sums.
theorem p878zs_walk_tail (t R : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 0 ≤ R) (m : ℕ) :
    p878zr_bumpDist t R m ≤
      2*(2*(m:ℝ)+1)^2*(R^(2*m)/(m.factorial:ℝ)^2)*p878zr_expSum (24*R) :=
  p878zr_walk_tail_if t R hR m (p878zs_hpath t ht ht1 R hR m)

theorem p878zs_no_critical_unit (t R α H : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hR : 0 < R) (hr : R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ¬ ∀ m : ℕ, 1 ≤ m → t/(m.factorial:ℝ)^(2*α) ≤ H*(p878zr_bumpDist t R m)^α :=
  p878zr_no_critical_walk_if t R α H ht0 ht1 hR hr hα hH
    (p878zs_hpath t ht0.le ht1 R hR.le)

theorem p878zs_no_critical_scaled (β t R α H : ℝ) (hβ : 0 < β) (ht : 0 < t) (ht1 : t ≤ 1)
    (hR : 0 < R) (hr : β*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ¬ ∀ m : ℕ, 1 ≤ m → β*t/(m.factorial:ℝ)^(2*α) ≤ H*(max 1 β*p878zr_bumpDist t (β*R) m)^α := by
  let C := H*(max 1 β)^α/β
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hh := p878zs_no_critical_unit t (β*R) α C ht ht1 (by positivity) hr hα hC
  intro h
  apply hh
  intro m hm
  have hD : 0 ≤ p878zr_bumpDist t (β*R) m := tsum_nonneg (p878zr_bump_nonneg t (β*R) (by positivity) m)
  have he := h m hm
  rw [Real.mul_rpow (by positivity) hD] at he
  apply (le_of_mul_le_mul_right ?_ hβ)
  calc
    (t/(m.factorial:ℝ)^(2*α))*β = β*t/(m.factorial:ℝ)^(2*α) := by ring
    _ ≤ _ := he
    _ = C*(p878zr_bumpDist t (β*R) m)^α*β := by dsimp [C]; field_simp

theorem p878zs_no_critical_physical (β t R α H : ℝ) (hβ : 0 < β) (ht : 0 < t) (ht1 : t ≤ 1)
    (hR : 0 < R) (hr : β*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ¬ ∀ m : ℕ, 1 ≤ m → β*t/(m.factorial:ℝ)^(2*α) ≤ H*(p878zr_scaledDist β t R m)^α := by
  intro h
  apply p878zs_no_critical_scaled β t R α H hβ ht ht1 hR hr hα hH
  intro m hm
  have hD : 0 ≤ p878zr_scaledDist β t R m := tsum_nonneg (p878zr_scaled_nonneg β t R hR.le m)
  exact (h m hm).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hD (p878zr_scaledDist_bound β t R hβ ht.le ht1 hR.le m) hα.le) hH)

end
end Lanzarini
