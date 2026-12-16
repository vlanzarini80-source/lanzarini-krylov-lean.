import P87_8w_PhysicalCompletion
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878w_real_restriction_jet (F : ℂ → ℂ) (R : ℝ)
    (hF : DifferentiableOn ℂ F (Metric.ball (0:ℂ) R)) (s : ℕ) (t : ℝ) (ht : |t| < R) :
    iteratedDeriv s (fun r : ℝ => (F (r:ℂ)).re) t = (iteratedDeriv s F (t:ℂ)).re := by
  induction s generalizing t with
  | zero => simp only [iteratedDeriv_zero]
  | succ s ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have ho : IsOpen {r : ℝ | |r| < R} := isOpen_lt continuous_abs continuous_const
    have he : iteratedDeriv s (fun r : ℝ => (F (r:ℂ)).re) =ᶠ[𝓝 t]
        (fun r : ℝ => (iteratedDeriv s F (r:ℂ)).re) := by
      filter_upwards [ho.mem_nhds ht] with r hr
      exact ih r hr
    rw [he.deriv_eq]
    have hball : (t:ℂ) ∈ Metric.ball (0:ℂ) R := by
      simpa [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using ht
    have hd := (p878w_iteratedDeriv_differentiableOn F (Metric.ball (0:ℂ) R) Metric.isOpen_ball hF s (t:ℂ) hball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hball)
    have hc := (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t Complex.ofRealCLM.hasFDerivAt
    have hh := (Complex.reCLM.hasFDerivAt.comp t hc).hasDerivAt
    have hh' : HasDerivAt (fun r : ℝ => (iteratedDeriv s F (r:ℂ)).re) (deriv (iteratedDeriv s F) (t:ℂ)).re t := by
      simpa [Function.comp_def] using hh
    exact hh'.deriv

theorem p878w_productTerm_real (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) (j n : ℕ) :
    p878w_productTerm a b j n (t:ℂ) = ((n:ℝ)^j*‖p873_series a b (t:ℂ) 0 n‖^2:ℝ) := by
  unfold p878w_productTerm
  rw [p878w_amplitude_conj a b C hC ha hb t ht n,mul_assoc]
  rw [mul_comm (star (p873_series a b (t:ℂ) 0 n)) (p873_series a b (t:ℂ) 0 n)]
  change (n:ℂ)^j*(p873_series a b (t:ℂ) 0 n*(starRingEnd ℂ) (p873_series a b (t:ℂ) 0 n)) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem p878w_physical_moment_derivative_termwise (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2) (h0 : ∀ x, U 0 x = x)
    (hadd : ∀ t r x, U (t+r) x=U t (U r x))
    (hgen : ∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
        y=(-Complex.I) • (p871_minimal a b).closure v)
    (j s : ℕ) (t : ℝ) (ht : |t| < R) :
    Tendsto (fun N => ∑ n ∈ Finset.range N,
      iteratedDeriv s (fun r : ℝ => (n:ℝ)^j*‖U r (p871_powerL2 a b 0) n‖^2) t)
      atTop (𝓝 (iteratedDeriv s (p878u_groupMoment a b U j) t)) := by
  have hCR : 3*C*R < 1 := (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  have ho : IsOpen {r : ℝ | |r| < R} := isOpen_lt continuous_abs continuous_const
  have hm : p878u_groupMoment a b U j =ᶠ[𝓝 t]
      (fun r : ℝ => (p878w_productMoment a b j (r:ℂ)).re) := by
    filter_upwards [ho.mem_nhds ht] with r hr
    have htime : 3*C*|r| < 1 := (mul_lt_mul_of_pos_left hr (by positivity)).trans hCR
    rw [p878w_physical_productMoment a b C hC ha hb hp U h0 hadd hgen j r htime]
    simp
  rw [hm.iteratedDeriv_eq,
    p878w_real_restriction_jet (p878w_productMoment a b j) R
      (p878w_productMoment_differentiableOn a b C R S hC hR hRS hCS ha hb j) s t ht]
  have hz : ‖(t:ℂ)‖ < R := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have h := p878w_productMoment_termwise a b C R S hC hR hRS hCS ha hb j s (t:ℂ) hz
  have hh := (Complex.continuous_re.tendsto _).comp h
  apply hh.congr'
  exact Filter.Eventually.of_forall (fun N => by
    change Complex.reCLM (∑ n ∈ Finset.range N, iteratedDeriv s (p878w_productTerm a b j n) (t:ℂ)) = _
    rw [map_sum Complex.reCLM]
    apply Finset.sum_congr rfl
    intro n hn
    change (iteratedDeriv s (p878w_productTerm a b j n) (t:ℂ)).re = _
    rw [← p878w_real_restriction_jet (p878w_productTerm a b j n) R
      (p878w_productTerm_differentiableOn a b C R hC hCR ha hb j n) s t ht]
    have he : (fun r : ℝ => (p878w_productTerm a b j n (r:ℂ)).re) =ᶠ[𝓝 t]
        (fun r : ℝ => (n:ℝ)^j*‖U r (p871_powerL2 a b 0) n‖^2) := by
      filter_upwards [ho.mem_nhds ht] with r hr
      have htime : 3*C*|r| < 1 := (mul_lt_mul_of_pos_left hr (by positivity)).trans hCR
      have htime' : 3*C*‖(r:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using htime
      rw [p878w_productTerm_real a b C hC ha hb r htime' j n]
      rw [p875_group_identification a b C hC ha hb hp U h0 hadd hgen r htime]
      exact Complex.ofReal_re _
    exact he.iteratedDeriv_eq s)

#print axioms p878w_real_restriction_jet
#print axioms p878w_productTerm_real
#print axioms p878w_physical_moment_derivative_termwise
end
end Lanzarini
