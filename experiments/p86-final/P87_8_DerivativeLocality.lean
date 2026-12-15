import P87_8_PhysicalMoments
import P87_8_VarianceLower
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

def p878_derivativeCoeff (a b : ℕ → ℝ) (j k : ℕ) : ℂ :=
  ((k:ℂ)+1)*p876_coeff (p871_power a b) j (k+1)

theorem p878_derivative_coeff_locality (M : ℕ) (hM : 0 < M)
    (a b : ℕ → ℝ) (j k : ℕ) (hk : k < 2*M-1) :
    p878_derivativeCoeff a (p877_cut_b M b) j k =
      p878_derivativeCoeff a b j k := by
  unfold p878_derivativeCoeff
  rw [p877_cut_coeff_locality M hM a b j (k+1) (by omega)]

-- Interior radius derivative majorant, obtained from the outer absolute sum.
theorem p878_scalar_derivative_abs (c : ℕ → ℂ) (R S : ℝ)
    (hR : 0 < R) (hS : 0 ≤ S) (hSR : S < R)
    (hc : Summable (fun k => ‖c k*(R:ℂ)^k‖)) :
    Summable (fun k : ℕ => ‖((k:ℂ)+1)*c (k+1)*(S:ℂ)^k‖) := by
  let B : ℝ := ∑' k, ‖c k*(R:ℂ)^k‖
  have hB : 0 ≤ B := tsum_nonneg (fun _ => norm_nonneg _)
  have hq : 0 ≤ S/R := div_nonneg hS hR.le
  have hq1 : S/R < 1 := (div_lt_one hR).2 hSR
  have hs := (p875_poly_geometric (S/R) hq hq1 1).mul_left (B/R)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro k
  have hk : ‖c (k+1)*(R:ℂ)^(k+1)‖ ≤ B :=
    hc.le_tsum (k+1) (fun _ _ => norm_nonneg _)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    pow_succ] at hk
  have hk' : ‖c (k+1)‖*R^k ≤ B/R := by
    apply (le_div_iff₀ hR).2
    simpa only [mul_assoc] using hk
  have hn : ‖(k:ℂ)+1‖ = (k:ℝ)+1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [norm_mul,norm_mul,hn,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hS,pow_one]
  calc
    _ = ((k:ℝ)+1)*(‖c (k+1)‖*R^k)*(S/R)^k := by
      rw [div_pow]
      field_simp [ne_of_gt hR] <;> ring
    _ ≤ ((k:ℝ)+1)*(B/R)*(S/R)^k := by gcongr
    _ = _ := by ring

-- Locality of the derivative series with explicit summable tails.
theorem p878_derivative_series_transfer (M : ℕ) (hM : 0 < M)
    (a b : ℕ → ℝ) (j : ℕ) (R : ℝ) (hR : 0 < R)
    (hi : Summable (fun k => ‖p878_derivativeCoeff a b j k*(R:ℂ)^k‖))
    (hf : Summable (fun k => ‖p878_derivativeCoeff a (p877_cut_b M b) j k*(R:ℂ)^k‖))
    (t : ℝ) (ht : |t| ≤ R) :
    ‖(∑' k, p878_derivativeCoeff a b j k*(t:ℂ)^k) -
      (∑' k, p878_derivativeCoeff a (p877_cut_b M b) j k*(t:ℂ)^k)‖ ≤
      (|t|/R)^(2*M-1) *
        ((∑' k : ℕ, ‖p878_derivativeCoeff a b j (k+(2*M-1))*(R:ℂ)^(k+(2*M-1))‖) +
         (∑' k : ℕ, ‖p878_derivativeCoeff a (p877_cut_b M b) j (k+(2*M-1))*(R:ℂ)^(k+(2*M-1))‖)) := by
  let L := 2*M-1
  let c := p878_derivativeCoeff a b j
  let d := p878_derivativeCoeff a (p877_cut_b M b) j
  have hsum (e : ℕ → ℂ) (he : Summable (fun k => ‖e k*(R:ℂ)^k‖)) :
      Summable (fun k => e k*(t:ℂ)^k) := by
    apply he.of_norm_bounded
    intro k
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hR]
    gcongr
  have hci := sum_add_tsum_nat_add L (hsum c hi)
  have hdi := sum_add_tsum_nat_add L (hsum d hf)
  have hp : (∑ k ∈ Finset.range L, d k*(t:ℂ)^k) =
      ∑ k ∈ Finset.range L, c k*(t:ℂ)^k := by
    apply Finset.sum_congr rfl
    intro k hk
    unfold c d
    rw [p878_derivative_coeff_locality M hM a b j k (Finset.mem_range.mp hk)]
  rw [hp] at hdi
  change ‖(∑' k, c k*(t:ℂ)^k)-(∑' k, d k*(t:ℂ)^k)‖ ≤ _
  rw [← hci, ← hdi]
  rw [show (∑ k ∈ Finset.range L, c k*(t:ℂ)^k) +
      (∑' k, c (k+L)*(t:ℂ)^(k+L)) -
      ((∑ k ∈ Finset.range L, c k*(t:ℂ)^k) +
      (∑' k, d (k+L)*(t:ℂ)^(k+L))) =
      (∑' k, c (k+L)*(t:ℂ)^(k+L)) -
      (∑' k, d (k+L)*(t:ℂ)^(k+L)) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add
    (p877_tail_bound c R hR hi L t ht)
    (p877_tail_bound d R hR hf L t ht)).trans_eq (by rw [mul_add]))

theorem p878_common_variance_near_zero (M : ℕ) (hM : 1 < M)
    (a b : ℕ → ℝ) (C R : ℝ) (hC : 0 < C) (hR : 0 < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hb1 : b 1 ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0,
      ((b 1)^2/2)*|t|^2 ≤ p878_variance a b t ∧
      ((b 1)^2/2)*|t|^2 ≤ p878_variance a (p877_cut_b M b) t ∧ |t| < R := by
  have hcut : p877_cut_b M b 1 = b 1 := by simp [p877_cut_b,hM]
  have hi := p878_physical_variance_eventually a b C R hC hR hCR ha hb hb1
  have hf := p878_physical_variance_eventually a (p877_cut_b M b) C R hC hR hCR ha
    (p877_cut_growth M b C hC hb) (by rw [hcut]; exact hb1)
  rw [hcut] at hf
  have hr : ∀ᶠ t : ℝ in 𝓝 0, |t| < R :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hR)
  filter_upwards [hi,hf,hr] with t hi' hf' hr'
  exact ⟨hi',hf',hr'⟩

#print axioms p878_derivative_coeff_locality
#print axioms p878_scalar_derivative_abs
#print axioms p878_derivative_series_transfer
#print axioms p878_common_variance_near_zero
end
end Lanzarini
