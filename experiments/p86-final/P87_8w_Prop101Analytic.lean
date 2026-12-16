import P87_8w_RealTermwise
import P87_8w_FullDisc
import P87_8v_PhysicalTail
open Filter Asymptotics
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878w_prop101_analytic (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
    ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
      (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x = U t (U r x)) ∧
      (∀ x, Continuous (fun t : ℝ => U t x)) ∧
      (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
        ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
          y=(-Complex.I) • (p871_minimal a b).closure v) ∧
      (∀ t k, 3*C*|t|<1 → U t (p871_powerL2 a b k) = p873_series a b (t:ℂ) k) ∧
      (∀ s : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ R → ∀ N : ℕ, s ≤ N → 1 ≤ N →
        ‖p878u_tailProj N (U t (p871_powerL2 a b s))‖ ≤
          B*(N:ℝ)^(s+1)*(3*C*R)^(N-s)) ∧
      (∀ j t, 3*C*|t| < 1 → p878w_productMoment a b j (t:ℂ) = (p878u_groupMoment a b U j t:ℂ)) ∧
      (∀ j s t, |t| < R →
        Tendsto (fun N => ∑ n ∈ Finset.range N,
          iteratedDeriv s (fun r : ℝ => (n:ℝ)^j*‖U r (p871_powerL2 a b 0) n‖^2) t)
          atTop (𝓝 (iteratedDeriv s (p878u_groupMoment a b U j) t))) ∧
      (∀ j s z, ‖z‖ < R →
        Tendsto (fun N => ∑ n ∈ Finset.range N, iteratedDeriv s (p878w_productTerm a b j n) z)
          atTop (𝓝 (iteratedDeriv s (p878w_productMoment a b j) z))) ∧
      (∀ j z, 0 < j → 3*C*‖z‖ < 1 →
        p878w_productMoment a b j z = z^2*p878v_holoMoment a b j z) ∧
      (∀ s p : ℕ, TendstoUniformlyOn
        (fun N (t : ℝ) => ∑ n ∈ Finset.range N, (n:ℝ)^p *
          ‖iteratedDeriv s (fun r : ℝ => U r (p871_powerL2 a b 0) n) t‖^2)
        (fun t : ℝ => ∑' n : ℕ, (n:ℝ)^p *
          ‖iteratedDeriv s (fun r : ℝ => U r (p871_powerL2 a b 0) n) t‖^2)
        atTop (Metric.closedBall (0:ℝ) R)) ∧
      (∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=0 ∧
        (∀ᶠ t : ℝ in 𝓝[≠] 0, D (t:ℂ)=(p878u_groupDeficit a b U t:ℂ)) ∧
        (p878w_productDeficit a b =ᶠ[𝓝[≠] 0] D)) := by
  obtain ⟨U,h0,hadd,hgen,hU⟩ := p878v_physical_group_exists a b C hC ha hb hp
  have hCR : 3*C*R < 1 := (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  have hCR' : 3*C*‖(R:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] using hCR
  have hb1 : b 1 ≠ 0 := ne_of_gt (hp 0)
  refine ⟨U,h0,hadd,?_,hgen,hU,?_,?_,?_,?_,?_,?_,p878v_holoDeficit a b,?_,?_,?_,?_⟩
  · apply p878v_strong_continuity U (p871_minimal a b).domain p872_dense_domain
    intro x
    exact continuous_iff_continuousAt.mpr (fun t =>
      (p878v_group_core_derivative_at a b C hC ha hb hp U hadd hU x t).continuousAt)
  · intro s
    obtain ⟨B,hB,h⟩ := p878v_projector_exact_tail a b C R hC hR hCR ha hb s
    refine ⟨B,hB,?_⟩
    intro t ht N hs hN
    have ht' : 3*C*|t| < 1 := (mul_le_mul_of_nonneg_left ht (by positivity)).trans_lt hCR
    rw [hU t s ht']
    exact h (t:ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs] using ht) N hs hN
  · exact p878w_physical_productMoment a b C hC ha hb hp U h0 hadd hgen
  · exact p878w_physical_moment_derivative_termwise a b C R S hC hR hRS hCS ha hb hp U h0 hadd hgen
  · intro j s z hz
    exact p878w_productMoment_termwise a b C R S hC hR hRS hCS ha hb j s z hz
  · intro j z hj hz
    exact p878w_productMoment_factor_disc a b C hC ha hb j hj z hz
  · exact p878u_group_uniform_real_derivatives a b C R S hC hR hRS hCS ha hb hp U h0 hadd hgen
  · exact p878v_holoDeficit_analytic a b C R hC hR hCR' ha hb hb1
  · have h := mem_of_mem_nhds (p878v_holoDeficit_real_eventually a b C R hC hR hCR' ha hb)
    simpa [p878v_extendedDeficit_zero a b hb1] using h
  · filter_upwards [(p878v_holoDeficit_real_eventually a b C R hC hR hCR' ha hb).filter_mono nhdsWithin_le_nhds,
      p878v_extendedDeficit_agrees a b C R hC hR hCR' ha hb hb1,
      (p878u_groupDeficit_eventually a b C hC ha hb hp U h0 hadd hgen).filter_mono nhdsWithin_le_nhds] with t he1 he2 he3
    rw [he1,← he2,he3]
  · exact p878w_manuscript_deficit_eq a b C R S hC hR hRS hCS ha hb hb1

#print axioms p878w_prop101_analytic
end
end Lanzarini
