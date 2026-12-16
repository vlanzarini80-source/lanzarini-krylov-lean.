import P87_8_FinalDeficitTransfer
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

def p878_rateTail (a b : ℕ → ℝ) (S : ℝ) (L : ℕ) : ℝ :=
  (∑' k : ℕ, ‖p878_derivativeCoeff a b 1 (k+L)*(S:ℂ)^(k+L)‖) / S^L

def p878_momentTail (a b : ℕ → ℝ) (R : ℝ) (j L : ℕ) : ℝ :=
  (∑' k : ℕ, ‖p876_coeff (p871_power a b) j (k+L)*(R:ℂ)^(k+L)‖) / R^L

theorem p878_rateTail_nonneg (a b : ℕ → ℝ) (S : ℝ) (hS : 0 < S) (L : ℕ) :
    0 ≤ p878_rateTail a b S L :=
  div_nonneg (tsum_nonneg (fun _ => norm_nonneg _)) (by positivity)

theorem p878_momentTail_nonneg (a b : ℕ → ℝ) (R : ℝ) (hR : 0 < R) (j L : ℕ) :
    0 ≤ p878_momentTail a b R j L :=
  div_nonneg (tsum_nonneg (fun _ => norm_nonneg _)) (by positivity)

theorem p878_Kprime_linear_bound (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hS : 0 < S) (hSR : S < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : |t| < S) :
    |deriv (p877_moment a b 1) t| ≤ p878_rateTail a b S 1 * |t| := by
  let c := p878_derivativeCoeff a b 1
  have h := p877_physical_coeff_hasSum a b C hC ha hb R hCR 1
  have hs : Summable (fun k => ‖c k*(S:ℂ)^k‖) :=
    p878_scalar_derivative_abs _ R S hR hS.le hSR h.summable.norm
  have htS : Summable (fun k => c k*(t:ℂ)^k) := by
    apply hs.of_norm_bounded
    intro k
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hS]
    gcongr
  have hz : c 0 = 0 := by
    simp [c,p878_derivativeCoeff,p878_coeff_one a b 1 (by decide)]
  have he : (∑' k, c k*(t:ℂ)^k) = ∑' k, c (k+1)*(t:ℂ)^(k+1) := by
    rw [htS.tsum_eq_zero_add,hz,zero_mul,zero_add]
  rw [p878_moment_derivative_series a b C R S hC hR hS hSR hCR ha hb t ht 1]
  change |(∑' k, c k*(t:ℂ)^k).re| ≤ _
  rw [he]
  have hh := p877_tail_bound c S hS hs 1 t ht.le
  calc
    _ ≤ ‖∑' k, c (k+1)*(t:ℂ)^(k+1)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := hh.trans_eq (by unfold p878_rateTail c; simp only [pow_one]; ring)

theorem p878_moment_uniform_bound (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : |t| ≤ R) (ht1 : |t| ≤ 1) :
    |p877_moment a b 1 t| ≤ (b 1)^2+p878_tailConstant a b R 1 := by
  have h := p878_moment_quadratic_remainder a b C R hC hR hCR ha hb t ht 1 (by decide)
  have h2 : |t|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) ht1
  have h3 : |t|^3 ≤ 1 := pow_le_one₀ (abs_nonneg _) ht1
  calc
    _ = |(p877_moment a b 1 t-(b 1)^2*t^2)+(b 1)^2*t^2| := by ring_nf
    _ ≤ |p877_moment a b 1 t-(b 1)^2*t^2| + |(b 1)^2*t^2| := by
      simpa only [Real.norm_eq_abs] using norm_add_le (p877_moment a b 1 t-(b 1)^2*t^2) ((b 1)^2*t^2)
    _ ≤ p878_tailConstant a b R 1*|t|^3 + (b 1)^2*|t|^2 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (b 1)),abs_pow]
      exact add_le_add_right h _
    _ ≤ _ := by
      have hE := p878_tailConstant_nonneg a b R hR 1
      nlinarith only [mul_le_mul_of_nonneg_left h3 hE,
        mul_le_mul_of_nonneg_left h2 (sq_nonneg (b 1))]

theorem p878_deficit_transfer_eventually (M : ℕ) (hM : 1 < M)
    (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hS : 0 < S) (hSR : S < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hb1 : b 1 ≠ 0) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ t : ℝ in 𝓝 0,
      |p878_deficit a b t - p878_deficit a (p877_cut_b M b) t| ≤ Q*|t|^(2*M-2) := by
  let d := p877_cut_b M b
  let L := 2*M-1
  let A := p878_rateTail a b S L + p878_rateTail a d S L
  let U := p878_rateTail a b S 1
  let T := p878_rateTail a d S 1
  let E := (b 1)^2+p878_tailConstant a b R 1 + ((d 1)^2+p878_tailConstant a d R 1)
  let B := p878_momentTail a b R 2 (2*M)+p878_momentTail a d R 2 (2*M)+
    (p878_momentTail a b R 1 (2*M)+p878_momentTail a d R 1 (2*M))*E
  let c := (b 1)^2/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 ≤ A := add_nonneg (p878_rateTail_nonneg a b S hS L) (p878_rateTail_nonneg a d S hS L)
  have hU : 0 ≤ U := p878_rateTail_nonneg a b S hS 1
  have hT : 0 ≤ T := p878_rateTail_nonneg a d S hS 1
  have hE : 0 ≤ E := by
    dsimp [E]
    have hi := p878_tailConstant_nonneg a b R hR 1
    have hf := p878_tailConstant_nonneg a d R hR 1
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    have h1 := p878_momentTail_nonneg a b R hR 1 (2*M)
    have h2 := p878_momentTail_nonneg a b R hR 2 (2*M)
    have h3 := p878_momentTail_nonneg a d R hR 1 (2*M)
    have h4 := p878_momentTail_nonneg a d R hR 2 (2*M)
    positivity
  refine ⟨(A*(U+T)/c+T^2*B/c^2)/(4*(b 1)^2), by positivity, ?_⟩
  have hv := p878_common_variance_near_zero M hM a b C R hC hR hCR ha hb hb1
  have hs : ∀ᶠ t : ℝ in 𝓝 0, |t| < S :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hS)
  have hone : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  filter_upwards [hv,hs,hone] with t hv' ht ht1
  by_cases hz : t = 0
  · subst t
    have hcut : d 1 = b 1 := by simp [d,p877_cut_b,hM]
    have hi := p878_Kprime_linear_bound a b C R S hC hR hS hSR hCR ha hb 0 (by simpa using hS)
    have hf := p878_Kprime_linear_bound a d C R S hC hR hS hSR hCR ha
      (p877_cut_growth M b C hC hb) 0 (by simpa using hS)
    simp only [abs_zero,mul_zero,abs_nonpos_iff] at hi hf
    simp [p878_deficit,hi,hf,d,show 2*M-2 ≠ 0 by omega]
  have hdg := p877_cut_growth M b C hC hb
  have hi := p878_Kprime_linear_bound a b C R S hC hR hS hSR hCR ha hb t ht
  have hf := p878_Kprime_linear_bound a d C R S hC hR hS hSR hCR ha hdg t ht
  have hsum : |deriv (p877_moment a b 1) t+deriv (p877_moment a d 1) t| ≤ (U+T)*|t| := by
    calc
      _ ≤ |deriv (p877_moment a b 1) t|+|deriv (p877_moment a d 1) t| := by
        simpa only [Real.norm_eq_abs] using norm_add_le (deriv (p877_moment a b 1) t) (deriv (p877_moment a d 1) t)
      _ ≤ _ := (add_le_add hi hf).trans_eq (by unfold U T; ring)
  have hm : |p877_moment a b 1 t+p877_moment a d 1 t| ≤ E := by
    calc
      _ ≤ |p877_moment a b 1 t|+|p877_moment a d 1 t| := by
        simpa only [Real.norm_eq_abs] using norm_add_le (p877_moment a b 1 t) (p877_moment a d 1 t)
      _ ≤ E := add_le_add
        (p878_moment_uniform_bound a b C R hC hR hCR ha hb t hv'.2.2.le ht1.le)
        (p878_moment_uniform_bound a d C R hC hR hCR ha hdg t hv'.2.2.le ht1.le)
  have hdiff := p878_physical_Kprime_transfer M (by omega) a b C R S hC hR hS hSR hCR ha hb t ht
  have hdiff' : |deriv (p877_moment a b 1) t-deriv (p877_moment a d 1) t| ≤ A*|t|^L := by
    rw [div_pow] at hdiff
    exact hdiff.trans_eq (by unfold A p878_rateTail L d; ring)
  have hvar := p878_physical_variance_transfer M (by omega) a b C R hC hR hCR ha hb t hv'.2.2.le E hE hm
  have hvar' : |p878_variance a b t-p878_variance a d t| ≤ B*|t|^(2*M) := by
    exact hvar.trans_eq (by unfold B p878_momentTail d; ring)
  exact p878_deficit_cut_bound M hM a b hb1 t A B (U+T) T c hz hc hA hB
    (add_nonneg hU hT) hT hv'.1 hv'.2.1 hdiff' hsum hf hvar'

theorem p878_deficit_transfer_bigO (M : ℕ) (hM : 1 < M)
    (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hS : 0 < S) (hSR : S < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hb1 : b 1 ≠ 0) :
    (fun t : ℝ => p878_deficit a b t-p878_deficit a (p877_cut_b M b) t)
      =O[𝓝 0] (fun t : ℝ => t^(2*M-2)) := by
  obtain ⟨Q,_,hQ⟩ := p878_deficit_transfer_eventually M hM a b C R S hC hR hS hSR hCR ha hb hb1
  apply Asymptotics.IsBigO.of_bound Q
  filter_upwards [hQ] with t ht
  simpa only [Real.norm_eq_abs,abs_pow] using ht

#print axioms p878_rateTail_nonneg
#print axioms p878_momentTail_nonneg
#print axioms p878_Kprime_linear_bound
#print axioms p878_moment_uniform_bound
#print axioms p878_deficit_transfer_eventually
#print axioms p878_deficit_transfer_bigO
end
end Lanzarini
