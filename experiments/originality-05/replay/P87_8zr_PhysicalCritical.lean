import P87_8zr_ScaleQ
import P87_8zr_WalkCritical
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology

theorem p878zr_bump_summable (t R : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 0 ≤ R) (m : ℕ) :
    Summable (p878zr_bumpTerm t R m) := by
  let x : ℝ := 2*(2+t)*R
  have hx : 0 ≤ x := by dsimp [x]; positivity
  refine Summable.of_nonneg_of_le (fun r => p878zr_bump_nonneg t R hR m r) ?_ ((Real.summable_pow_div_factorial (4*x)).mul_left 4)
  intro r
  refine (p878zr_bump_bound t R ht ht1 hR m r).trans ?_
  change 4*((r:ℝ)+1)^2*(x^r/(r.factorial:ℝ)) ≤ _
  have h : (r:ℝ)+1 ≤ (2:ℝ)^r := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=r))
  have h' : ((r:ℝ)+1)^2 ≤ (4:ℝ)^r := by
    rw [show (4:ℝ)^r=((2:ℝ)^r)^2 by rw [←pow_mul, Nat.mul_comm r 2,pow_mul]; norm_num]
    gcongr
  rw [show (4*x)^r = (4:ℝ)^r*x^r by rw [mul_pow]]
  calc
    _ ≤ 4*(4:ℝ)^r*(x^r/(r.factorial:ℝ)) := by gcongr
    _ = _ := by ring

theorem p878zr_scaled_nonneg (β t R : ℝ) (hR : 0 ≤ R) (m r : ℕ) :
    0 ≤ p878zr_scaledTerm β t R m r := by unfold p878zr_scaledTerm; positivity

theorem p878zr_scaledDist_bound (β t R : ℝ) (hβ : 0 < β) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 0 ≤ R) (m : ℕ) :
    p878zr_scaledDist β t R m ≤ max 1 β*p878zr_bumpDist t (β*R) m := by
  have hs := (p878zr_bump_summable t (β*R) ht ht1 (by positivity) m).mul_left (max 1 β)
  have he := p878zr_scaledTerm_bound β t R hβ hR m
  have hs' := Summable.of_nonneg_of_le (p878zr_scaled_nonneg β t R hR m) he hs
  unfold p878zr_scaledDist p878zr_bumpDist
  rw [←tsum_mul_left]
  exact hs'.tsum_le_tsum he hs

-- This is a fixed-beta counterexample in the explicitly defined physical
-- cut-derived Taylor distance, not just the upper envelope.
theorem p878zr_no_critical_physical (β R α H : ℝ) (hβ : 0 < β) (hR : 0 < R)
    (hr : 2*β*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ¬ ∀ m : ℕ, 1 ≤ m → β*t/(m.factorial:ℝ)^(2*α) ≤ H*(p878zr_scaledDist β t R m)^α := by
  obtain ⟨t,ht,ht1,hh⟩ := p878zr_no_critical_scaled β R α H hβ hR hr hα hH
  refine ⟨t,ht,ht1,?_⟩
  intro h
  apply hh
  intro m hm
  have hD : 0 ≤ p878zr_scaledDist β t R m := tsum_nonneg (p878zr_scaled_nonneg β t R hR.le m)
  exact (h m hm).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hD (p878zr_scaledDist_bound β t R hβ ht.le ht1 hR.le m) hα.le) hH)

end
end Lanzarini
