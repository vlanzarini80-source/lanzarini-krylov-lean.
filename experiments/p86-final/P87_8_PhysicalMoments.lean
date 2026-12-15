import P87_8_AnalyticMoments
open Filter Asymptotics
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

theorem p878_numberedSeries_zeroShift (a b : ℕ → ℝ) (m : ℕ) (z : ℂ) :
    p878_numberedSeries a b m 0 z = ∑' k, p877_numberedTerm a b m k z := by
  unfold p878_numberedSeries
  apply tsum_congr
  intro k
  simp only [p878_numberedShift, p877_numberedTerm, Nat.add_zero]

theorem p878_numberedZero_eq (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) :
    p878_numberedSeries a b 0 0 z = p873_series a b z 0 := by
  apply lp.ext
  funext n
  rw [p878_numberedSeries_zeroShift,
    p877_numbered_coordinate a b C hC ha hb z hz 0 n]
  simp [p877_number]

theorem p878_moment_inner_eq (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) (m : ℕ) :
    inner ℂ (p873_series a b (t:ℂ) 0)
      (p878_numberedSeries a b m 0 (t:ℂ)) =
      (p877_moment a b m t : ℂ) := by
  rw [← p878_numberedZero_eq a b C hC ha hb (t:ℂ) ht,
    p878_numberedSeries_zeroShift, p878_numberedSeries_zeroShift]
  exact p877_physical_moment a b C hC ha hb (t:ℂ) ht m

def p878_momentRate (a b : ℕ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (inner ℂ ((-Complex.I) • p873_series a b (t:ℂ) 1)
      (p878_numberedSeries a b m 0 (t:ℂ)) +
    inner ℂ (p873_series a b (t:ℂ) 0)
      ((-Complex.I) • p878_numberedSeries a b m 1 (t:ℂ))).re

theorem p878_physical_moment_deriv (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 ≤ R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : |t| < R) (m : ℕ) :
    HasDerivAt (p877_moment a b m) (p878_momentRate a b m t) t := by
  have ht' : ‖(t:ℂ)‖ < R := by
    simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have htC : 3*C*‖(t:ℂ)‖ < 1 :=
    (mul_lt_mul_of_pos_left ht' (by positivity : 0 < 3*C)).trans hCR
  have hc := p878_numberedSeries_deriv a b C R hC hR hCR ha hb m 0 (t:ℂ) ht'
  have hf := hc.hasFDerivAt.restrictScalars ℝ
  have hr := (hf.comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
  have hv : HasDerivAt (fun r : ℝ => p878_numberedSeries a b m 0 (r:ℂ))
      ((-Complex.I) • p878_numberedSeries a b m 1 (t:ℂ)) t := by
    simpa [Function.comp_def] using hr
  have hm := p878_moment_complex_deriv a b C hC ha hb t m htC hv
  have hd := (Complex.reCLM.hasFDerivAt.comp t hm.hasFDerivAt).hasDerivAt
  have hd' : HasDerivAt (fun r : ℝ => (inner ℂ (p873_series a b (r:ℂ) 0)
      (p878_numberedSeries a b m 0 (r:ℂ))).re)
      (p878_momentRate a b m t) t := by
    simpa [Function.comp_def,p878_momentRate] using hd
  apply hd'.congr_of_eventuallyEq
  have hn : Metric.ball (0:ℝ) R ∈ 𝓝 t :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using ht)
  filter_upwards [hn] with r hr'
  have hrt : |r| < R := by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using hr'
  have hrc : 3*C*‖(r:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (mul_lt_mul_of_pos_left hrt (by positivity : 0 < 3*C)).trans hCR
  rw [p878_moment_inner_eq a b C hC ha hb r hrc m]
  simp

theorem p878_physical_Kprime (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 ≤ R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : |t| < R) :
    deriv (p877_moment a b 1) t = p878_momentRate a b 1 t :=
  (p878_physical_moment_deriv a b C R hC hR hCR ha hb t ht 1).deriv

#print axioms p878_numberedSeries_zeroShift
#print axioms p878_numberedZero_eq
#print axioms p878_moment_inner_eq
#print axioms p878_physical_moment_deriv
#print axioms p878_physical_Kprime
end
end Lanzarini
