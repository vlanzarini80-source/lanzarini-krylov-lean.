import P87_8u_SpatialClosure
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

def p878u_coordinateJet (a b : ℕ → ℝ) (s n : ℕ) (t : ℝ) : ℂ :=
  (-Complex.I)^s * p873_series a b (t:ℂ) s n

theorem p878u_coordinateJet_deriv (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (s n : ℕ) (t : ℝ) (ht : 3*C*|t| < 1) :
    HasDerivAt (p878u_coordinateJet a b s n)
      (p878u_coordinateJet a b (s+1) n t) t := by
  have hz : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have h := (p874_series_deriv a b C hC ha hb (t:ℂ) hz s).hasFDerivAt.restrictScalars ℝ
  have hd := (h.comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
  have hv : HasDerivAt (fun r : ℝ => p873_series a b (r:ℂ) s)
      ((-Complex.I) • p873_series a b (t:ℂ) (s+1)) t := by
    simpa [Function.comp_def] using hd
  have he := (((p875_eval n).restrictScalars ℝ).hasFDerivAt.comp t hv.hasFDerivAt).hasDerivAt
  have hc : HasDerivAt (fun r : ℝ => p873_series a b (r:ℂ) s n)
      ((-Complex.I) * p873_series a b (t:ℂ) (s+1) n) t := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, p875_eval] using he
  simpa only [p878u_coordinateJet,pow_succ,mul_assoc] using hc.const_mul ((-Complex.I)^s)

theorem p878u_coordinate_iteratedDeriv (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (s n : ℕ) (t : ℝ) (ht : 3*C*|t| < 1) :
    iteratedDeriv s (fun r : ℝ => p873_series a b (r:ℂ) 0 n) t =
      p878u_coordinateJet a b s n t := by
  induction s generalizing t with
  | zero => simp [p878u_coordinateJet]
  | succ s ih =>
    rw [iteratedDeriv_succ]
    have hd := p878u_coordinateJet_deriv a b C hC ha hb s n t ht
    have ho : IsOpen {r : ℝ | 3*C*|r| < 1} :=
      isOpen_lt (continuous_const.mul continuous_abs) continuous_const
    have hh : HasDerivAt (iteratedDeriv s (fun r : ℝ => p873_series a b (r:ℂ) 0 n))
        (p878u_coordinateJet a b (s+1) n t) t := by
      apply hd.congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds ht] with r hr
      exact ih r hr
    exact hh.deriv

theorem p878u_uniform_real_derivatives (a b : ℕ → ℝ)
    (C R S : ℝ) (hC : 0 < C) (hR : 0 < R) (hRS : R < S)
    (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (s p : ℕ) :
    TendstoUniformlyOn
      (fun N (t : ℝ) => ∑ n ∈ Finset.range N, (n:ℝ)^p *
        ‖iteratedDeriv s (fun r : ℝ => p873_series a b (r:ℂ) 0 n) t‖^2)
      (fun t : ℝ => ∑' n : ℕ, (n:ℝ)^p *
        ‖iteratedDeriv s (fun r : ℝ => p873_series a b (r:ℂ) 0 n) t‖^2)
      atTop (Metric.closedBall (0:ℝ) R) := by
  obtain ⟨w,hw,hw0,hbound⟩ :=
    p878u_uniform_weighted_majorant a b C R S hC hR hRS hCS ha hb s p
  apply tendstoUniformlyOn_tsum_nat hw
  intro n t ht
  have htR : |t| ≤ R := by simpa [Metric.mem_closedBall,Real.dist_eq,sub_zero] using ht
  have hzR : ‖(t:ℂ)‖ ≤ R := by simpa [Complex.norm_real,Real.norm_eq_abs] using htR
  have htime : 3*C*|t| < 1 := by
    exact (mul_le_mul_of_nonneg_left htR (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),
    p878u_coordinate_iteratedDeriv a b C hC ha hb s n t htime]
  unfold p878u_coordinateJet
  rw [norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul]
  exact hbound (t:ℂ) hzR n

#print axioms p878u_coordinateJet_deriv
#print axioms p878u_coordinate_iteratedDeriv
#print axioms p878u_uniform_real_derivatives
end
end Lanzarini
