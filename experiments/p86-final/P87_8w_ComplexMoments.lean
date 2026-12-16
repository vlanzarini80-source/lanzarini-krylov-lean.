import P87_8v_HolomorphicExtension
import P87_8u_SpatialClosure
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878w_real_power (a b : ℕ → ℝ) (k n : ℕ) :
    star (p871_power a b k n) = p871_power a b k n := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n=0 <;> simp [p871_power,hn]
  | succ k ih =>
    by_cases hn : n=0 <;> simp [p871_power,p871_step,hn,ih]

theorem p878w_amplitude_conj (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) (n : ℕ) :
    p873_series a b (-(t:ℂ)) 0 n = star (p873_series a b (t:ℂ) 0 n) := by
  have ht' : 3*C*‖-(t:ℂ)‖ < 1 := by simpa only [norm_neg] using ht
  have hp := (p875_eval n).hasSum (p871_analytic_series a b C hC ha hb (t:ℂ) ht).hasSum
  have hm := (p875_eval n).hasSum (p871_analytic_series a b C hC ha hb (-(t:ℂ)) ht').hasSum
  change HasSum (fun k : ℕ => ((-Complex.I*(t:ℂ))^k/(k.factorial:ℂ))*p871_power a b k n)
    (p873_series a b (t:ℂ) 0 n) at hp
  change HasSum (fun k : ℕ => ((-Complex.I*(-(t:ℂ)))^k/(k.factorial:ℂ))*p871_power a b k n)
    (p873_series a b (-(t:ℂ)) 0 n) at hm
  have hc := Complex.conjCLE.toContinuousLinearMap.hasSum hp
  have he : (fun k : ℕ => Complex.conjCLE (((-Complex.I*(t:ℂ))^k/(k.factorial:ℂ))*p871_power a b k n)) =
      (fun k : ℕ => ((-Complex.I*(-(t:ℂ)))^k/(k.factorial:ℂ))*p871_power a b k n) := by
    funext k
    change star (((-Complex.I*(t:ℂ))^k/(k.factorial:ℂ))*p871_power a b k n) = _
    simp [p878w_real_power]
  change HasSum (fun k : ℕ => Complex.conjCLE (((-Complex.I*(t:ℂ))^k/(k.factorial:ℂ))*p871_power a b k n)) (Complex.conjCLE (p873_series a b (t:ℂ) 0 n)) at hc
  rw [he] at hc
  exact hm.unique hc

def p878w_productMoment (a b : ℕ → ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (n:ℂ)^j*p873_series a b (-z) 0 n*p873_series a b z 0 n

theorem p878w_productMoment_real (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) (j : ℕ) :
    p878w_productMoment a b j (t:ℂ) = (p877_moment a b j t:ℂ) := by
  rw [p878w_productMoment,p877_moment,Complex.ofReal_tsum]
  congr 1
  funext n
  rw [p878w_amplitude_conj a b C hC ha hb t ht n,mul_assoc]
  rw [mul_comm (star (p873_series a b (t:ℂ) 0 n)) (p873_series a b (t:ℂ) 0 n)]
  change (n:ℂ)^j*(p873_series a b (t:ℂ) 0 n*(starRingEnd ℂ) (p873_series a b (t:ℂ) 0 n)) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem p878w_productMoment_majorant (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) :
    ∃ w : ℕ → ℝ, Summable w ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ n : ℕ,
      ‖(n:ℂ)^j*p873_series a b (-z) 0 n*p873_series a b z 0 n‖ ≤ w n := by
  obtain ⟨w,hw,hw0,hbound⟩ := p878u_uniform_weighted_majorant a b C R S hC hR hRS hCS ha hb 0 j
  refine ⟨w,hw,?_⟩
  intro z hz n
  have h1 := hbound z hz n
  have h2 := hbound (-z) (by rwa [norm_neg]) n
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have hineq : 2*‖p873_series a b (-z) 0 n‖*‖p873_series a b z 0 n‖ ≤
      ‖p873_series a b (-z) 0 n‖^2+‖p873_series a b z 0 n‖^2 := by
    nlinarith [sq_nonneg (‖p873_series a b (-z) 0 n‖-‖p873_series a b z 0 n‖)]
  have he := mul_le_mul_of_nonneg_left hineq (show 0 ≤ (n:ℝ)^j by positivity)
  linarith

#print axioms p878w_real_power
#print axioms p878w_amplitude_conj
#print axioms p878w_productMoment_real
#print axioms p878w_productMoment_majorant
end
end Lanzarini
