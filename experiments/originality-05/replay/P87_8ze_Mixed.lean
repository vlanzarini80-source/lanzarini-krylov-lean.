import P87_8_AnalyticMoments
import P87_8ze_LocalSeries
open Filter
open scoped ENNReal Topology BigOperators
namespace Lanzarini
noncomputable section

def p878ze_mix (a b : ℕ → ℝ) (s : ℕ) (t : ℝ) : ℂ :=
  inner ℂ (p878_numberedSeries a b 1 0 (t:ℂ)) (p878_numberedSeries a b 0 s (t:ℂ))

def p878ze_mixCoeff (a b : ℕ → ℝ) (s r : ℕ) : ℂ :=
  ∑ pq ∈ Finset.antidiagonal r, inner ℂ
    (p878_numberedShift a b 1 0 pq.1 1) (p878_numberedShift a b 0 s pq.2 1)

theorem p878ze_term_scale (a b : ℕ → ℝ) (m s k : ℕ) (t : ℂ) :
    p878_numberedShift a b m s k t = t^k • p878_numberedShift a b m s k 1 := by
  unfold p878_numberedShift
  rw [smul_smul]
  congr 1
  simp only [mul_one,mul_pow]
  ring

theorem p878ze_mix_hasSum (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (s : ℕ) (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) :
    HasSum (fun r : ℕ => p878ze_mixCoeff a b s r*(t:ℂ)^r) (p878ze_mix a b s t) := by
  have hn (m v : ℕ) : Summable (fun k => ‖p878_numberedShift a b m v k (t:ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => p878_numberedShift_majorized a b C ‖(t:ℂ)‖ hC (norm_nonneg _) ha hb m v k (t:ℂ) le_rfl)
      (p878_majorant_summable C ‖(t:ℂ)‖ m v hC (norm_nonneg _) ht)
  have h := p877_inner_antidiagonal (fun k => p878_numberedShift a b 1 0 k (t:ℂ))
    (fun k => p878_numberedShift a b 0 s k (t:ℂ)) (hn 1 0) (hn 0 s)
  convert h using 1
  funext r
  unfold p878ze_mixCoeff
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro pq hp
  have he := Finset.mem_antidiagonal.mp hp
  change _ = inner ℂ (p878_numberedShift a b 1 0 pq.1 (t:ℂ)) (p878_numberedShift a b 0 s pq.2 (t:ℂ))
  rw [p878ze_term_scale a b 1 0 pq.1 (t:ℂ), p878ze_term_scale a b 0 s pq.2 (t:ℂ),
    inner_smul_left,inner_smul_right,map_pow,Complex.conj_ofReal,← he,pow_add]
  ring

theorem p878ze_shift_coord (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m s n : ℕ) :
    p878_numberedSeries a b m s z n = (p877_number m n:ℂ)*p873_series a b z s n := by
  have hw := (p875_eval n).hasSum (p878_numberedShift_summable a b C ‖z‖ hC (norm_nonneg _) hz ha hb m s z le_rfl).hasSum
  have hu := (p875_eval n).hasSum (p871_shifted_series a b C hC ha hb z hz s).hasSum
  have he := hu.mul_left (p877_number m n:ℂ)
  have heq : (fun k => p875_eval n (p878_numberedShift a b m s k z)) =
      (fun k => (p877_number m n : ℂ) *
        p875_eval n (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+s))) := by
    funext k
    change ((-Complex.I*z)^k/(k.factorial:ℂ)) *
      ((p877_number m n : ℂ) * p871_power a b (k+s) n) = _
    change _ = (p877_number m n : ℂ) *
      (((-Complex.I*z)^k/(k.factorial:ℂ)) * p871_power a b (k+s) n)
    ring
  rw [heq] at hw
  exact hw.unique he

theorem p878ze_mix_coordinate (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (s : ℕ) (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) :
    p878ze_mix a b s t = ∑' n : ℕ,
      (n:ℂ)*star (p873_series a b (t:ℂ) 0 n)*p873_series a b (t:ℂ) s n := by
  unfold p878ze_mix
  rw [lp.inner_eq_tsum]
  congr 1
  funext n
  rw [p878ze_shift_coord a b C hC ha hb _ ht 1 0 n,
    p878ze_shift_coord a b C hC ha hb _ ht 0 s n]
  simp [p877_number,RCLike.inner_apply]
  ring

def p878ze_K (a b : ℕ → ℝ) (t : ℝ) : ℝ := (p878ze_mix a b 0 t).re
def p878ze_Q (a b : ℕ → ℝ) (t : ℝ) : ℝ := -(p878ze_mix a b 1 t).re + a 0*p878ze_K a b t
def p878ze_KCoeff (a b : ℕ → ℝ) (r : ℕ) : ℝ := (p878ze_mixCoeff a b 0 r).re
def p878ze_QCoeff (a b : ℕ → ℝ) (r : ℕ) : ℝ :=
  -(p878ze_mixCoeff a b 1 r).re + a 0*p878ze_KCoeff a b r

theorem p878ze_mix_zero (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) :
    p878ze_mix a b 0 t = ((∑' n : ℕ, (n:ℝ)*‖p873_series a b (t:ℂ) 0 n‖^2 : ℝ):ℂ) := by
  rw [p878ze_mix_coordinate a b C hC ha hb 0 t ht, Complex.ofReal_tsum]
  congr 1
  funext n
  rw [mul_assoc, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem p878ze_real_hasSum (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (s : ℕ) (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) :
    HasSum (fun r : ℕ => (p878ze_mixCoeff a b s r).re*t^r) (p878ze_mix a b s t).re := by
  have h := Complex.hasSum_re (p878ze_mix_hasSum a b C hC ha hb s t ht)
  simpa only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using h

theorem p878ze_KQ_hasSum (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) :
    HasSum (fun r => p878ze_KCoeff a b r*t^r) (p878ze_K a b t) ∧
    HasSum (fun r => p878ze_QCoeff a b r*t^r) (p878ze_Q a b t) := by
  have hk := p878ze_real_hasSum a b C hC ha hb 0 t ht
  have hq := (p878ze_real_hasSum a b C hC ha hb 1 t ht).neg.add (hk.mul_left (a 0))
  refine ⟨hk,?_⟩
  convert hq using 1
  funext r
  simp [p878ze_QCoeff,p878ze_KCoeff]
  ring

theorem p878ze_KQ_analytic_jet (a b : ℕ → ℝ) (C R : ℝ) (hC : 0 < C) (hR : 0 < R)
    (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    AnalyticAt ℝ (p878ze_K a b) 0 ∧ AnalyticAt ℝ (p878ze_Q a b) 0 ∧
    (∀ r, p878ze_KCoeff a b r = iteratedDeriv r (p878ze_K a b) 0/(r.factorial:ℝ)) ∧
    (∀ r, p878ze_QCoeff a b r = iteratedDeriv r (p878ze_Q a b) 0/(r.factorial:ℝ)) := by
  have hs (t : ℝ) (ht : |t| ≤ R) := p878ze_KQ_hasSum a b C hC ha hb t (by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_lt hCR)
  have hk := fun t ht => (hs t ht).1
  have hq := fun t ht => (hs t ht).2
  exact ⟨(p878ze_local_hasFPowerSeries _ _ R hR hk).analyticAt,
    (p878ze_local_hasFPowerSeries _ _ R hR hq).analyticAt,
    p878ze_local_jet _ _ R hR hk,p878ze_local_jet _ _ R hR hq⟩

#print axioms p878ze_term_scale
#print axioms p878ze_mix_hasSum
#print axioms p878ze_shift_coord
#print axioms p878ze_mix_coordinate
#print axioms p878ze_mix_zero
#print axioms p878ze_real_hasSum
#print axioms p878ze_KQ_hasSum
#print axioms p878ze_KQ_analytic_jet
end
end Lanzarini
