import P87_8zk_SemiBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
namespace Lanzarini
noncomputable section
open Filter
open scoped Topology BigOperators

-- Joint absolute coefficient l1 norm on the fixed closed disk of radius R.
def p878zk_distance (R : ℝ) (m : ℕ) : ℝ :=
  ∑' r : ℕ, (|p878zk_deltaK m r|+|p878zk_deltaQ m r|)*R^r

def p878zk_majorant (R : ℝ) (r : ℕ) : ℝ :=
  4*(r:ℝ)*(6*R)^r/(r.factorial:ℝ)

theorem p878zk_majorant_summable (R : ℝ) :
    Summable (p878zk_majorant R) := by
  apply (summable_nat_add_iff 1).mp
  have hs := (Real.summable_pow_div_factorial (6*R)).mul_left (4*(6*R))
  convert hs using 1
  funext n
  unfold p878zk_majorant
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem p878zk_weighted_bound (R : ℝ) (hR : 0 ≤ R) (m : ℕ) (hm : 1 ≤ m) (r : ℕ) :
    (|p878zk_deltaK m r|+|p878zk_deltaQ m r|)*R^r ≤ p878zk_majorant R r := by
  have h := p878zk_difference_bound m hm r
  by_cases hr : r < 2*m
  · rw [if_pos hr] at h
    exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (by unfold p878zk_majorant; positivity)
  · rw [if_neg hr] at h
    calc
      _ ≤ (4*((r:ℝ)*6^r/(r.factorial:ℝ)))*R^r := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by unfold p878zk_majorant; rw [mul_pow]; ring

theorem p878zk_distance_summable (R : ℝ) (hR : 0 ≤ R) (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun r : ℕ => (|p878zk_deltaK m r|+|p878zk_deltaQ m r|)*R^r) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (p878zk_weighted_bound R hR m hm)
    (p878zk_majorant_summable R)

theorem p878zk_distance_tail (R : ℝ) (hR : 0 ≤ R) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ p878zk_distance R m ∧
    p878zk_distance R m ≤ ∑' k : ℕ, p878zk_majorant R (k+2*m) := by
  let f (r : ℕ) := (|p878zk_deltaK m r|+|p878zk_deltaQ m r|)*R^r
  have hs : Summable f := p878zk_distance_summable R hR m hm
  have hzero : ∑ r ∈ Finset.range (2*m), f r=0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hr' := Finset.mem_range.mp hr
    simp [f,p878zk_deltaK,p878zk_deltaQ,p878zk_semi_K_local m r hm (by omega),p878zk_semi_Q_local m r hm hr']
  have he := hs.sum_add_tsum_nat_add (2*m)
  rw [hzero,zero_add] at he
  refine ⟨tsum_nonneg (fun _ => by positivity),?_⟩
  unfold p878zk_distance
  rw [←he]
  exact ((summable_nat_add_iff (2*m)).2 hs).tsum_le_tsum
    (fun k => p878zk_weighted_bound R hR m hm (k+2*m))
    ((summable_nat_add_iff (2*m)).2 (p878zk_majorant_summable R))

theorem p878zk_majorant_tail_tendsto (R : ℝ) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, p878zk_majorant R (k+n)) atTop (𝓝 0) := by
  have hs := p878zk_majorant_summable R
  have hconst : Tendsto (fun _ : ℕ => ∑' k : ℕ, p878zk_majorant R k) atTop (𝓝 (∑' k : ℕ, p878zk_majorant R k)) := tendsto_const_nhds
  have h := hconst.sub hs.hasSum.tendsto_sum_nat
  convert h using 1
  · funext n
    linarith [hs.sum_add_tsum_nat_add n]
  · simp

-- Epsilon-form discontinuity: for every fixed analytic radius and every
-- positive input tolerance there exists an actual chain at distance 1
-- in the sup norm on diagonal parameters (not just a finite truncation).
theorem p878zk_inverse_discontinuous_l1 (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ p878zk_distance R m < ε ∧
      (∀ n, |p878zk_bump m n-p878zk_flat n| ≤ 1) ∧
      |p878zk_bump m m-p878zk_flat m| = 1 := by
  have h := (Metric.tendsto_nhds.mp (p878zk_majorant_tail_tendsto R)) ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let m := N+1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have ht := hN (2*m) (by dsimp [m]; omega)
  rw [Real.dist_eq,sub_zero] at ht
  have htail0 : 0 ≤ ∑' k : ℕ, p878zk_majorant R (k+2*m) :=
    tsum_nonneg (fun _ => by unfold p878zk_majorant; positivity)
  rw [abs_of_nonneg htail0] at ht
  exact ⟨m,hm,(p878zk_distance_tail R hR.le m hm).2.trans_lt ht,p878zk_bump_sup m⟩

#print axioms p878zk_majorant_summable
#print axioms p878zk_weighted_bound
#print axioms p878zk_distance_summable
#print axioms p878zk_distance_tail
#print axioms p878zk_majorant_tail_tendsto
#print axioms p878zk_inverse_discontinuous_l1
end
end Lanzarini
