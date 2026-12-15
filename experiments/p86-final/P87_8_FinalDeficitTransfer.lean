import P87_8_ScalarDerivative
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

theorem p878_physical_Kprime_transfer (M : ℕ) (hM : 0 < M)
    (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hS : 0 < S) (hSR : S < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : |t| < S) :
    |deriv (p877_moment a b 1) t -
      deriv (p877_moment a (p877_cut_b M b) 1) t| ≤
      (|t|/S)^(2*M-1) *
        ((∑' k : ℕ, ‖p878_derivativeCoeff a b 1 (k+(2*M-1))*(S:ℂ)^(k+(2*M-1))‖) +
         (∑' k : ℕ, ‖p878_derivativeCoeff a (p877_cut_b M b) 1 (k+(2*M-1))*(S:ℂ)^(k+(2*M-1))‖)) := by
  let d := p877_cut_b M b
  have hd := p877_cut_growth M b C hC hb
  have hi := p877_physical_coeff_hasSum a b C hC ha hb R hCR 1
  have hf := p877_physical_coeff_hasSum a d C hC ha hd R hCR 1
  have hsi : Summable (fun k => ‖p878_derivativeCoeff a b 1 k*(S:ℂ)^k‖) :=
    p878_scalar_derivative_abs _ R S hR hS.le hSR hi.summable.norm
  have hsf : Summable (fun k => ‖p878_derivativeCoeff a d 1 k*(S:ℂ)^k‖) :=
    p878_scalar_derivative_abs _ R S hR hS.le hSR hf.summable.norm
  rw [p878_moment_derivative_series a b C R S hC hR hS hSR hCR ha hb t ht 1,
    p878_moment_derivative_series a d C R S hC hR hS hSR hCR ha hd t ht 1]
  have hh := p878_derivative_series_transfer M hM a b 1 S hS hsi hsf t ht.le
  exact (by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _ : |(∑' k, p878_derivativeCoeff a b 1 k*(t:ℂ)^k).re -
      (∑' k, p878_derivativeCoeff a d 1 k*(t:ℂ)^k).re| ≤
      ‖(∑' k, p878_derivativeCoeff a b 1 k*(t:ℂ)^k) -
        (∑' k, p878_derivativeCoeff a d 1 k*(t:ℂ)^k)‖).trans hh

theorem p878_physical_variance_transfer (M : ℕ) (hM : 0 < M)
    (a b : ℕ → ℝ) (C R : ℝ) (hC : 0 < C) (hR : 0 < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : |t| ≤ R) (B : ℝ)
    (hB : 0 ≤ B)
    (hs : |p877_moment a b 1 t + p877_moment a (p877_cut_b M b) 1 t| ≤ B) :
    |p878_variance a b t - p878_variance a (p877_cut_b M b) t| ≤
    ((∑' k : ℕ, ‖p876_coeff (p871_power a b) 2 (k+2*M)*(R:ℂ)^(k+2*M)‖) +
     (∑' k : ℕ, ‖p876_coeff (p871_power a (p877_cut_b M b)) 2 (k+2*M)*(R:ℂ)^(k+2*M)‖) +
     ((∑' k : ℕ, ‖p876_coeff (p871_power a b) 1 (k+2*M)*(R:ℂ)^(k+2*M)‖) +
      (∑' k : ℕ, ‖p876_coeff (p871_power a (p877_cut_b M b)) 1 (k+2*M)*(R:ℂ)^(k+2*M)‖))*B) / R^(2*M) * |t|^(2*M) := by
  let T (j : ℕ) := (∑' k : ℕ, ‖p876_coeff (p871_power a b) j (k+2*M)*(R:ℂ)^(k+2*M)‖) +
    (∑' k : ℕ, ‖p876_coeff (p871_power a (p877_cut_b M b)) j (k+2*M)*(R:ℂ)^(k+2*M)‖)
  have h (j : ℕ) : |p877_moment a b j t - p877_moment a (p877_cut_b M b) j t| ≤
      (T j/R^(2*M))*|t|^(2*M) := by
    have hh := p877_moment_transfer M hM a b C R hC hR hCR ha hb t ht j
    change _ ≤ (|t|/R)^(2*M)*T j at hh
    rw [div_pow] at hh
    exact hh.trans_eq (by ring)
  unfold p878_variance
  have hh := p878_variance_error _ _ _ _ (T 1/R^(2*M)) (T 2/R^(2*M)) B t (2*M) (h 1) (h 2) hs hB
  exact hh.trans_eq (by change _ = (T 2 + T 1*B)/R^(2*M)*|t|^(2*M); ring)

#print axioms p878_physical_Kprime_transfer
#print axioms p878_physical_variance_transfer
end
end Lanzarini
