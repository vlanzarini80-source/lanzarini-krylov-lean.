import P87_8w_ComplexIdentity
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

def p878w_productTerm (a b : ℕ → ℝ) (j n : ℕ) (z : ℂ) : ℂ :=
  (n:ℂ)^j*p873_series a b (-z) 0 n*p873_series a b z 0 n

theorem p878w_productTerm_differentiableOn (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j n : ℕ) :
    DifferentiableOn ℂ (p878w_productTerm a b j n) (Metric.ball (0:ℂ) R) := by
  intro z hz
  have hzR : ‖z‖ < R := by simpa [Metric.mem_ball,dist_zero_right] using hz
  have htime : 3*C*‖z‖ < 1 := (mul_lt_mul_of_pos_left hzR (by positivity)).trans hCR
  have htime' : 3*C*‖-z‖ < 1 := by simpa only [norm_neg] using htime
  have hplus := (p875_eval n).differentiableAt.comp z
    (p874_series_deriv a b C hC ha hb z htime 0).differentiableAt
  have hminus := (p875_eval n).differentiableAt.comp (-z)
    (p874_series_deriv a b C hC ha hb (-z) htime' 0).differentiableAt
  have hp : DifferentiableAt ℂ (fun z => p873_series a b z 0 n) z := hplus
  have hm : DifferentiableAt ℂ (fun z => p873_series a b (-z) 0 n) z := hminus.comp z differentiableAt_id.neg
  exact (((hasDerivAt_const z ((n:ℂ)^j)).differentiableAt.mul hm).mul hp).differentiableWithinAt

theorem p878w_iteratedDeriv_differentiableOn (F : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (s : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv s F) U := by
  induction s with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ s ih => rw [iteratedDeriv_succ]; exact ih.deriv hU

theorem p878w_iteratedDeriv_sum_on (F : ℕ → ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U) (N s : ℕ) :
    Set.EqOn (iteratedDeriv s (fun z => ∑ n ∈ Finset.range N, F n z))
      (fun z => ∑ n ∈ Finset.range N, iteratedDeriv s (F n) z) U := by
  induction s with
  | zero => intro z hz; simp only [iteratedDeriv_zero]
  | succ s ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv s (fun z => ∑ n ∈ Finset.range N, F n z) =ᶠ[𝓝 z]
        (fun z => ∑ n ∈ Finset.range N, iteratedDeriv s (F n) z) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact ih hw
    rw [he.deriv_eq,deriv_fun_sum]
    · simp only [iteratedDeriv_succ]
    · intro n hn
      exact (p878w_iteratedDeriv_differentiableOn (F n) U hU (hF n) s z hz).differentiableAt (hU.mem_nhds hz)

theorem p878w_productMoment_all_derivatives (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j s : ℕ) :
    TendstoLocallyUniformlyOn
      (fun N => iteratedDeriv s (fun z => ∑ n ∈ Finset.range N, p878w_productTerm a b j n z))
      (iteratedDeriv s (p878w_productMoment a b j)) atTop (Metric.ball (0:ℂ) R) := by
  let U := Metric.ball (0:ℂ) R
  let F : ℕ → ℂ → ℂ := fun N z => ∑ n ∈ Finset.range N, p878w_productTerm a b j n z
  have hU : IsOpen U := Metric.isOpen_ball
  have hCR : 3*C*R < 1 := (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  have hF : ∀ N, DifferentiableOn ℂ (F N) U := by
    intro N z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.fun_sum
    intro n hn
    exact (p878w_productTerm_differentiableOn a b C R hC hCR ha hb j n z hz).differentiableAt (hU.mem_nhds hz)
  have hbase : TendstoLocallyUniformlyOn F (p878w_productMoment a b j) atTop U := by
    obtain ⟨w,hw,hbound⟩ := p878w_productMoment_majorant a b C R S hC hR hRS hCS ha hb j
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    apply tendstoUniformlyOn_tsum_nat hw
    intro n z hz
    exact hbound z (le_of_lt (by simpa [U,Metric.mem_ball,dist_zero_right] using hz)) n
  change TendstoLocallyUniformlyOn (fun N => iteratedDeriv s (F N)) _ atTop U
  induction s with
  | zero => simpa only [iteratedDeriv_zero] using hbase
  | succ s ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Filter.Eventually.of_forall (fun N => p878w_iteratedDeriv_differentiableOn (F N) U hU (hF N) s)) hU

theorem p878w_productMoment_termwise (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j s : ℕ) (z : ℂ) (hz : ‖z‖ < R) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, iteratedDeriv s (p878w_productTerm a b j n) z)
      atTop (𝓝 (iteratedDeriv s (p878w_productMoment a b j) z)) := by
  have hh : z ∈ Metric.ball (0:ℂ) R := by simpa [Metric.mem_ball,dist_zero_right] using hz
  have hCR : 3*C*R < 1 := (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  have h := (p878w_productMoment_all_derivatives a b C R S hC hR hRS hCS ha hb j s).tendsto_at hh
  apply h.congr'
  exact Filter.Eventually.of_forall (fun N => p878w_iteratedDeriv_sum_on (p878w_productTerm a b j)
    (Metric.ball (0:ℂ) R) Metric.isOpen_ball
    (fun n => p878w_productTerm_differentiableOn a b C R hC hCR ha hb j n) N s hh)

#print axioms p878w_productTerm_differentiableOn
#print axioms p878w_iteratedDeriv_differentiableOn
#print axioms p878w_iteratedDeriv_sum_on
#print axioms p878w_productMoment_all_derivatives
#print axioms p878w_productMoment_termwise
end
end Lanzarini
