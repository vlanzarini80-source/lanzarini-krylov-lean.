import P87_8v_CyclicDomain
open Filter
open scoped ENNReal BigOperators InnerProductSpace Topology
namespace Lanzarini
noncomputable section

theorem p878v_shiftedSeries_derivReal (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (s : ℕ) (t : ℝ) (ht : 3*C*|t| < 1) :
    HasDerivAt (fun r : ℝ => p873_series a b (r:ℂ) s)
      ((-Complex.I) • p873_series a b (t:ℂ) (s+1)) t := by
  have hz : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have h := (p874_series_deriv a b C hC ha hb (t:ℂ) hz s).hasFDerivAt.restrictScalars ℝ
  have hd := (h.comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def] using hd

theorem p878v_shiftedSeries_schrodinger (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (s : ℕ) (t : ℝ) (ht : 3*C*|t| < 1) :
    ∃ x : (p871_minimal a b).closure.domain, x.val = p873_series a b (t:ℂ) s ∧
      HasDerivAt (fun r : ℝ => p873_series a b (r:ℂ) s)
        ((-Complex.I) • (p871_minimal a b).closure x) t := by
  have hz : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  obtain ⟨x,hx,hAx⟩ := p873_closure_series_action a b C hC ha hb (t:ℂ) hz s
  refine ⟨x,hx,?_⟩
  rw [hAx]
  exact p878v_shiftedSeries_derivReal a b C hC ha hb s t ht

theorem p878v_shiftedSeries_gram (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) (s k : ℕ) (t : ℝ) (ht : 3*C*|t| < 1) :
    inner ℂ (p873_series a b (t:ℂ) s) (p873_series a b (t:ℂ) k) =
      inner ℂ (p871_powerL2 a b s) (p871_powerL2 a b k) := by
  let T := (p871_minimal a b).closure
  let u : ℝ → p871_L2 := fun r => p873_series a b (r:ℂ) s
  let v : ℝ → p871_L2 := fun r => p873_series a b (r:ℂ) k
  let f : ℝ → ℂ := fun r => inner ℂ (u r) (v r)
  have hd : Dense (↑T.domain : Set p871_L2) :=
    p872_dense_domain.mono (LinearPMap.domain_mono.monotone (p871_minimal a b).le_closure)
  have hs := p874_selfAdjoint_symmetric T hd
    (p872_jacobi_closure_selfAdjoint a b hp (p871_carleman_divergence b C hC hp hb))
  have hc : 0 < 3*C := by positivity
  have hR : 0 < 1/(3*C) := by positivity
  have he (r : ℝ) (hr : r ∈ Metric.ball (0:ℝ) (1/(3*C))) : HasDerivAt f 0 r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hr
    have hh := (lt_div_iff₀ hc).mp hr
    obtain ⟨x,hx,hux⟩ := p878v_shiftedSeries_schrodinger a b C hC ha hb s r (by linarith)
    obtain ⟨y,hy,hvy⟩ := p878v_shiftedSeries_schrodinger a b C hC ha hb k r (by linarith)
    have h := HasDerivAt.inner ℂ hux hvy
    apply h.congr_deriv
    rw [← hx,← hy,inner_smul_right,inner_smul_left,map_neg,Complex.conj_I,neg_neg]
    rw [hs x y]
    ring
  have hz : (0:ℝ) ∈ Metric.ball (0:ℝ) (1/(3*C)) := by simpa [Metric.mem_ball] using hR
  have ht' : t ∈ Metric.ball (0:ℝ) (1/(3*C)) := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    apply (lt_div_iff₀ hc).2
    linarith
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℝ) (1/(3*C))).isPreconnected
    (fun r hr => (he r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (he r hr).deriv) ht' hz
  simpa [f,u,v,p874_series_zero] using hconst

#print axioms p878v_shiftedSeries_derivReal
#print axioms p878v_shiftedSeries_schrodinger
#print axioms p878v_shiftedSeries_gram
end
end Lanzarini
