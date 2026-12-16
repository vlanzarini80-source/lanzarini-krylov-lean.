import P87_8_CoefficientTransfer
open Filter
open scoped ENNReal Topology
namespace Lanzarini
noncomputable section

theorem p878v_powerSeries_analytic {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (c : ℕ → 𝕜) (R : ℝ) (hR : 0 < R)
    (hs : Summable (fun k : ℕ => ‖c k‖*R^k)) :
    AnalyticAt 𝕜 (fun z : 𝕜 => ∑' k : ℕ, c k*z^k) 0 := by
  let p := FormalMultilinearSeries.ofScalars 𝕜 c
  let r : NNReal := ⟨R,hR.le⟩
  have hr : (r:ℝ≥0∞) ≤ p.radius :=
    p.le_radius_of_summable (r:=r) (by simpa only [p,r,FormalMultilinearSeries.ofScalars_norm] using hs)
  have hr0 : 0 < (r:ℝ≥0∞) := ENNReal.coe_pos.mpr (by exact_mod_cast hR)
  have hp := p.hasFPowerSeriesOnBall (hr0.trans_le hr)
  have he : p.sum = (fun z : 𝕜 => ∑' k : ℕ, c k*z^k) := by
    funext z
    unfold FormalMultilinearSeries.sum
    simp only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
  rw [← he]
  exact hp.analyticAt

def p878v_realCoeff (a b : ℕ → ℝ) (j k : ℕ) : ℝ :=
  (p876_coeff (p871_power a b) j k).re

def p878v_normalizedMoment (a b : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, p878v_realCoeff a b j (k+2)*t^k

theorem p878v_realCoeff_summable (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) :
    Summable (fun k : ℕ => ‖p878v_realCoeff a b j (k+2)‖*R^k) := by
  let c := p876_coeff (p871_power a b) j
  have h := (p877_physical_coeff_hasSum a b C hC ha hb R hCR j).summable.norm
  have h0 : Summable (fun k : ℕ => ‖c k‖*R^k) := by
    simpa only [c,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] using h
  have hh := ((summable_nat_add_iff 2).2 h0).mul_left (1/R^2)
  apply hh.of_nonneg_of_le (fun k => by positivity)
  intro k
  change ‖p878v_realCoeff a b j (k+2)‖*R^k ≤
    (1/R^2)*(‖c (k+2)‖*R^(k+2))
  have he : (1/R^2)*(‖c (k+2)‖*R^(k+2)) = ‖c (k+2)‖*R^k := by
    rw [pow_add]
    field_simp [hR.ne']
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Complex.abs_re_le_norm _

theorem p878v_normalizedMoment_analytic (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) :
    AnalyticAt ℝ (p878v_normalizedMoment a b j) 0 :=
  p878v_powerSeries_analytic _ R hR (p878v_realCoeff_summable a b C R hC hR hCR ha hb j)

theorem p878v_normalizedMoment_zero (a b : ℕ → ℝ) (j : ℕ) (hj : 0 < j) :
    p878v_normalizedMoment a b j 0 = (b 1)^2 := by
  unfold p878v_normalizedMoment
  rw [tsum_eq_single 0]
  · simp [p878v_realCoeff,p878_coeff_two a b j hj, pow_two]
  · intro k hk
    simp [zero_pow hk]

theorem p878v_moment_factorization (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (j : ℕ) (hj : 0 < j) (t : ℝ) (ht : 3*C*|t| < 1) :
    p877_moment a b j t = t^2 * p878v_normalizedMoment a b j t := by
  have ht' : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have hc := Complex.hasSum_re (p877_physical_coeff_hasSum a b C hC ha hb t ht' j)
  have hs : HasSum (fun k : ℕ => p878v_realCoeff a b j k*t^k) (p877_moment a b j t) := by
    simpa [p878v_realCoeff,p877_moment,← Complex.ofReal_pow,Complex.mul_re] using hc
  have h0 : p878v_realCoeff a b j 0 = 0 := by simp [p878v_realCoeff,p878_coeff_zero a b j hj]
  have h1 : p878v_realCoeff a b j 1 = 0 := by simp [p878v_realCoeff,p878_coeff_one a b j hj]
  rw [← hs.tsum_eq,hs.summable.tsum_eq_zero_add]
  simp only [h0,zero_mul,zero_add]
  rw [((summable_nat_add_iff 1).2 hs.summable).tsum_eq_zero_add]
  simp only [Nat.zero_add,h1,zero_mul,zero_add]
  unfold p878v_normalizedMoment
  rw [← tsum_mul_left]
  congr 1
  funext k
  rw [show k+1+1 = k+2 by omega,pow_add]
  ring

#print axioms p878v_powerSeries_analytic
#print axioms p878v_realCoeff_summable
#print axioms p878v_normalizedMoment_analytic
#print axioms p878v_normalizedMoment_zero
#print axioms p878v_moment_factorization
end
end Lanzarini
