import P87_8zm_Factorial
namespace Lanzarini
noncomputable section
open scoped Topology
open Filter

-- At the critical exponent, a sufficiently small fixed radius already
-- rules out the Hölder bound; no claim for arbitrary R at equality.
theorem p878zm_no_fact_critical_small_radius (A β R α H : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (hr : 24*A*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ¬ p878zm_modulusFor A β R (p878zm_fact (2*α)) (p878zm_fact (2*α))
      (fun t => H*(max 0 t)^α) := by
  intro h
  let x : ℝ := (24*A*R)^2
  let L : ℝ := (2*A*(1+A))*p878zm_expSum (24*A*R)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := by dsimp [x]; nlinarith [sq_nonneg (24*A*R-1), mul_pos (show 0 < 24*A*R by positivity) (show 0 < 1-24*A*R by linarith)]
  have hL : 0 ≤ L := mul_nonneg (by positivity) (p878zm_expSum_nonneg _ (by positivity))
  have hz (m : ℕ) (hm : 1 ≤ m) : 1 ≤ (H*L^α)*(x^α)^m := by
    have hf : 0 < (m.factorial:ℝ) := by positivity
    have hb : 0 ≤ p878zm_tailBound A R m := by
      unfold p878zm_tailBound
      exact mul_nonneg hL (by positivity)
    have ht := p878zm_diag_lower A β R 1 hA hβ hβA hR.le _ _ (p878zm_fact_weights (2*α) (by positivity)) _ h m hm
    rw [max_eq_right hb] at ht
    have hh := ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb (p878zm_fact_tail A R hA hR.le m) hα.le) hH)
    change 1/(m.factorial:ℝ)^(2*α) ≤ H*(L*(x^m/(m.factorial:ℝ)^2))^α at hh
    rw [Real.mul_rpow hL (by positivity), Real.div_rpow (by positivity) (by positivity),
      p878zm_pow_rpow x hx m α, p878zm_pow_rpow _ hf.le 2 α] at hh
    have he : (((m.factorial:ℝ)^α)^2) = (m.factorial:ℝ)^(2*α) := by
      rw [pow_two, ← Real.rpow_add hf]; congr 1; ring
    rw [he] at hh
    have hfa : 0 < (m.factorial:ℝ)^(2*α) := by positivity
    have hh' := (div_le_iff₀ hfa).mp hh
    apply hh'.trans_eq
    field_simp
  have hxα : x^α < 1 := by
    have hh := Real.rpow_lt_rpow hx hx1 hα
    simpa using hh
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hx α) hxα).const_mul (H*L^α)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (1/2) (by norm_num))
  have ht' := hN (N+1) (by omega)
  rw [Real.dist_eq,sub_zero] at ht'
  linarith [hz (N+1) (by omega),le_abs_self ((H*L^α)*(x^α)^(N+1))]

end
end Lanzarini
