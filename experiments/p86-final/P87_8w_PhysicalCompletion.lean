import P87_8w_ManuscriptDeficit
import P87_8w_TermwiseDerivatives
import P87_8v_PhysicalClosure
open Filter Asymptotics
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878w_physical_productMoment (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2) (h0 : ∀ x, U 0 x = x)
    (hadd : ∀ t r x, U (t+r) x=U t (U r x))
    (hgen : ∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
        y=(-Complex.I) • (p871_minimal a b).closure v)
    (j : ℕ) (t : ℝ) (ht : 3*C*|t| < 1) :
    p878w_productMoment a b j (t:ℂ) = (p878u_groupMoment a b U j t:ℂ) := by
  have ht' : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  rw [p878w_productMoment_real a b C hC ha hb t ht' j,
    p878u_groupMoment_eq a b C hC ha hb hp U h0 hadd hgen j t ht]

theorem p878w_physical_manuscript_closure (a b : ℕ → ℝ) (C R S : ℝ)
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
      (∀ j t, 3*C*|t| < 1 → p878w_productMoment a b j (t:ℂ) = (p878u_groupMoment a b U j t:ℂ)) ∧
      (∀ j s z, ‖z‖ < R →
        Tendsto (fun N => ∑ n ∈ Finset.range N, iteratedDeriv s (p878w_productTerm a b j n) z)
          atTop (𝓝 (iteratedDeriv s (p878w_productMoment a b j) z))) ∧
      (∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=0 ∧
        (∀ᶠ t : ℝ in 𝓝[≠] 0, D (t:ℂ)=(p878u_groupDeficit a b U t:ℂ)) ∧
        (p878w_productDeficit a b =ᶠ[𝓝[≠] 0] D)) := by
  obtain ⟨U,h0,hadd,hcont,hgen,hweighted,D,hD,hDz,hDe⟩ :=
    p878v_physical_closure a b C R S hC hR hRS hCS ha hb hp
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  have hb1 : b 1 ≠ 0 := ne_of_gt (hp 0)
  refine ⟨U,h0,hadd,hcont,hgen,?_,?_,p878v_holoDeficit a b,?_,?_,?_,?_⟩
  · exact p878w_physical_productMoment a b C hC ha hb hp U h0 hadd hgen
  · exact p878w_productMoment_termwise a b C R S hC hR hRS hCS ha hb
  · exact p878v_holoDeficit_analytic a b C R hC hR hCR ha hb hb1
  · have h := mem_of_mem_nhds (p878v_holoDeficit_real_eventually a b C R hC hR hCR ha hb)
    simpa [p878v_extendedDeficit_zero a b hb1] using h
  · filter_upwards [(p878v_holoDeficit_real_eventually a b C R hC hR hCR ha hb).filter_mono nhdsWithin_le_nhds,
      p878v_extendedDeficit_agrees a b C R hC hR hCR ha hb hb1,
      (p878u_groupDeficit_eventually a b C hC ha hb hp U h0 hadd hgen).filter_mono nhdsWithin_le_nhds] with t he1 he2 he3
    rw [he1,← he2,he3]
  · exact p878w_manuscript_deficit_eq a b C R S hC hR hRS hCS ha hb hb1

#print axioms p878w_physical_productMoment
#print axioms p878w_physical_manuscript_closure
end
end Lanzarini
