import P87_8v_DenseIsometry
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878v_transport_graph (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t r : ℝ) (ht : 3*C*|t| < 1) (hr : 3*C*|r| < 1)
    (T : p871_L2 →ₗᵢ[ℂ] p871_L2)
    (hT : ∀ k, T (p871_powerL2 a b k) = p873_series a b (t:ℂ) k)
    (s : ℕ) :
    (T (p873_series a b (r:ℂ) s), T (p873_series a b (r:ℂ) (s+1))) ∈
      (p871_minimal a b).closure.graph := by
  have ht' : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have hr' : 3*C*‖(r:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using hr
  let f : ℕ → p871_L2 × p871_L2 := fun k =>
    (((-Complex.I*(r:ℂ))^k/(k.factorial:ℂ)) • p873_series a b (t:ℂ) (k+s),
     ((-Complex.I*(r:ℂ))^k/(k.factorial:ℂ)) • p873_series a b (t:ℂ) (k+(s+1)))
  have hs (j : ℕ) : HasSum
      (fun k : ℕ => (((-Complex.I*(r:ℂ))^k/(k.factorial:ℂ)) • p873_series a b (t:ℂ) (k+j)))
      (T (p873_series a b (r:ℂ) j)) := by
    have h := T.toContinuousLinearMap.hasSum (p871_shifted_series a b C hC ha hb (r:ℂ) hr' j).hasSum
    simpa [p873_series,hT] using h
  have hp : HasSum f (T (p873_series a b (r:ℂ) s),T (p873_series a b (r:ℂ) (s+1))) :=
    (hs s).prodMk (hs (s+1))
  have hc : IsClosed (↑(p871_minimal a b).closure.graph : Set (p871_L2 × p871_L2)) :=
    (p872_minimal_closable a b).closure_isClosed
  apply hc.mem_of_tendsto hp.tendsto_sum_nat
  exact Eventually.of_forall (fun n => (p871_minimal a b).closure.graph.sum_mem
    (fun k _ => (p871_minimal a b).closure.graph.smul_mem _
      (by simpa only [Nat.add_assoc] using p873_graph_series a b C hC ha hb (t:ℂ) ht' (k+s))))

theorem p878v_transport_schrodinger (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t r : ℝ) (ht : 3*C*|t| < 1) (hr : 3*C*|r| < 1)
    (T : p871_L2 →ₗᵢ[ℂ] p871_L2)
    (hT : ∀ k, T (p871_powerL2 a b k) = p873_series a b (t:ℂ) k)
    (s : ℕ) :
    ∃ x : (p871_minimal a b).closure.domain, x.val = T (p873_series a b (r:ℂ) s) ∧
      HasDerivAt (fun q : ℝ => T (p873_series a b (q:ℂ) s))
        ((-Complex.I) • (p871_minimal a b).closure x) r := by
  obtain ⟨x,hx,hAx⟩ := (LinearPMap.mem_graph_iff _).mp
    (p878v_transport_graph a b C hC ha hb t r ht hr T hT s)
  refine ⟨x,hx,?_⟩
  rw [hAx]
  have h := p878v_shiftedSeries_derivReal a b C hC ha hb s r hr
  have hf := ((T.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp r h.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply] using hf

theorem p878v_local_add_on_series (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) (t r : ℝ)
    (htr : 3*C*(|t|+|r|) < 1)
    (T : p871_L2 →ₗᵢ[ℂ] p871_L2)
    (hT : ∀ k, T (p871_powerL2 a b k) = p873_series a b (t:ℂ) k)
    (s : ℕ) :
    T (p873_series a b (r:ℂ) s) = p873_series a b ((t+r:ℝ):ℂ) s := by
  let A := (p871_minimal a b).closure
  let R := 1/(3*C)-|t|
  have hc : 0 < 3*C := by positivity
  have ht : 3*C*|t| < 1 := by linarith [mul_nonneg (le_of_lt hc) (abs_nonneg r)]
  have hR : 0 < R := by
    dsimp [R]
    have h := (lt_div_iff₀ hc).2 (by linarith : |t| * (3*C) < 1)
    linarith
  have hrR : r ∈ Metric.ball (0:ℝ) R := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    dsimp [R]
    have h := (lt_div_iff₀ hc).2 (by linarith : (|t|+|r|)*(3*C)<1)
    linarith
  have hd : Dense (↑A.domain : Set p871_L2) :=
    p872_dense_domain.mono (LinearPMap.domain_mono.monotone (p871_minimal a b).le_closure)
  have hs := p874_selfAdjoint_symmetric A hd
    (p872_jacobi_closure_selfAdjoint a b hp (p871_carleman_divergence b C hC hp hb))
  have hball (q : ℝ) (hq : q ∈ Metric.ball (0:ℝ) R) : 3*C*(|t|+|q|) < 1 := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hq
    have h : |t|+|q| < 1/(3*C) := by dsimp [R] at hq; linarith
    have hh := (lt_div_iff₀ hc).mp h
    linarith
  apply p874_symmetric_solution_unique A hs
    (fun q : ℝ => T (p873_series a b (q:ℂ) s))
    (fun q : ℝ => p873_series a b ((t+q:ℝ):ℂ) s) R hR _ _ _ r hrR
  · intro q hq
    have h := hball q hq
    exact p878v_transport_schrodinger a b C hC ha hb t q ht
      (by linarith [mul_nonneg (le_of_lt hc) (abs_nonneg t)]) T hT s
  · intro q hq
    have h := hball q hq
    have hq' : 3*C*|t+q| < 1 :=
      (mul_le_mul_of_nonneg_left (abs_add_le t q) hc.le).trans_lt h
    obtain ⟨x,hx,hder⟩ := p878v_shiftedSeries_schrodinger a b C hC ha hb s (t+q) hq'
    refine ⟨x,hx,?_⟩
    have hqD : HasDerivAt (fun r : ℝ => t+r) 1 q := by
      simpa [id] using (hasDerivAt_const q t).add (hasDerivAt_id q)
    have h := hder.hasFDerivAt.comp q hqD.hasFDerivAt
    simpa [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply] using h.hasDerivAt
  · simpa [p874_series_zero,hT]

#print axioms p878v_transport_graph
#print axioms p878v_transport_schrodinger
#print axioms p878v_local_add_on_series
end
end Lanzarini
