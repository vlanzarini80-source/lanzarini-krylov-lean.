import P87_8_DerivativeLocality
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

def p878_scalarSeries (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' k, c k*z^k

theorem p878_scalar_term_deriv (c : ℕ → ℂ) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => c (k+1)*w^(k+1))
      (((k:ℂ)+1)*c (k+1)*z^k) z := by
  have h := ((hasDerivAt_id z).pow (k+1)).const_mul (c (k+1))
  convert h using 1 <;> simp [Nat.cast_add, mul_comm, mul_left_comm, mul_assoc]

theorem p878_scalar_series_deriv (c : ℕ → ℂ) (R S : ℝ)
    (hR : 0 < R) (hS : 0 < S) (hSR : S < R)
    (hc : Summable (fun k => ‖c k*(R:ℂ)^k‖))
    (z : ℂ) (hz : ‖z‖ < S) :
    HasDerivAt (p878_scalarSeries c)
      (∑' k : ℕ, ((k:ℂ)+1)*c (k+1)*z^k) z := by
  let B : ℕ → ℝ := fun k => ‖((k:ℂ)+1)*c (k+1)*(S:ℂ)^k‖
  have hB : Summable B := p878_scalar_derivative_abs c R S hR hS.le hSR hc
  have hb (k : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) S) :
      ‖((k:ℂ)+1)*c (k+1)*w^k‖ ≤ B k := by
    have hw' : ‖w‖ ≤ S := (show ‖w‖ < S by simpa [Metric.mem_ball,dist_zero_right] using hw).le
    unfold B
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS]
    gcongr
  have hu := tendstoUniformlyOn_tsum_nat hB hb
  have hs (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) S) : Summable (fun k => c k*w^k) := by
    have hw' : ‖w‖ ≤ R := (show ‖w‖ < S by simpa [Metric.mem_ball,dist_zero_right] using hw).le.trans hSR.le
    apply hc.of_norm_bounded
    intro k
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    gcongr
  apply hasDerivAt_of_tendstoUniformlyOn
    (f := fun N w => c 0 + ∑ k ∈ Finset.range N, c (k+1)*w^(k+1))
    (g := p878_scalarSeries c) Metric.isOpen_ball hu
  · exact Filter.Eventually.of_forall (fun N w _ =>
      (HasDerivAt.fun_sum (u := Finset.range N)
        (fun k _ => p878_scalar_term_deriv c k w)).const_add _)
  · intro w hw
    have h := hs w hw
    have ht := ((summable_nat_add_iff 1).2 h).hasSum.tendsto_sum_nat
    unfold p878_scalarSeries
    rw [h.tsum_eq_zero_add]
    simpa using tendsto_const_nhds.add ht
  · simpa [Metric.mem_ball,dist_zero_right] using hz

theorem p878_moment_derivative_series (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hS : 0 < S) (hSR : S < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : |t| < S) (j : ℕ) :
    deriv (p877_moment a b j) t =
      (∑' k, p878_derivativeCoeff a b j k*(t:ℂ)^k).re := by
  let c := p876_coeff (p871_power a b) j
  have h := p877_physical_coeff_hasSum a b C hC ha hb R hCR j
  have ht' : ‖(t:ℂ)‖ < S := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have hd := p878_scalar_series_deriv c R S hR hS hSR h.summable.norm (t:ℂ) ht'
  have hf := hd.hasFDerivAt.restrictScalars ℝ
  have hr := (hf.comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
  have hh : HasDerivAt (fun r : ℝ => p878_scalarSeries c (r:ℂ))
      (∑' k, p878_derivativeCoeff a b j k*(t:ℂ)^k) t := by
    simpa [Function.comp_def,p878_derivativeCoeff,c] using hr
  have hdreal := (Complex.reCLM.hasFDerivAt.comp t hh.hasFDerivAt).hasDerivAt
  have hd' : HasDerivAt (fun r : ℝ => (p878_scalarSeries c (r:ℂ)).re)
      (∑' k, p878_derivativeCoeff a b j k*(t:ℂ)^k).re t := by
    simpa [Function.comp_def] using hdreal
  have hm : HasDerivAt (p877_moment a b j)
      (∑' k, p878_derivativeCoeff a b j k*(t:ℂ)^k).re t := by
    apply hd'.congr_of_eventuallyEq
    have hn : Metric.ball (0:ℝ) S ∈ 𝓝 t :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using ht)
    filter_upwards [hn] with r hr'
    have hrt : |r| < S := by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using hr'
    have hrc : 3*C*‖(r:ℂ)‖ < 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at hCR
      exact (mul_le_mul_of_nonneg_left (hrt.le.trans hSR.le) (by positivity)).trans_lt hCR
    unfold p878_scalarSeries
    rw [(p877_physical_coeff_hasSum a b C hC ha hb r hrc j).tsum_eq]
    rfl
  exact hm.deriv

#print axioms p878_scalar_term_deriv
#print axioms p878_scalar_series_deriv
#print axioms p878_moment_derivative_series
end
end Lanzarini
