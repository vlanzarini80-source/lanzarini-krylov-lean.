import P87_8zn_Central
namespace Lanzarini
noncomputable section
open scoped Topology
open Filter

-- At the critical exponent, a sufficiently small fixed radius already
-- rules out the Hölder bound; no claim for arbitrary R at equality.
theorem p878zn_no_fact_critical_extended_radius (A β R α H : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (hr : 12*A*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ¬ p878zm_modulusFor A β R (p878zm_fact (2*α)) (p878zm_fact (2*α))
      (fun t => H*(max 0 t)^α) := by
  intro h
  let x : ℝ := (12*A*R)^2
  let L : ℝ := (2*A*(1+A))*p878zm_expSum (24*A*R)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := by dsimp [x]; nlinarith [sq_nonneg (12*A*R-1), mul_pos (show 0 < 12*A*R by positivity) (show 0 < 1-12*A*R by linarith)]
  have hL : 0 ≤ L := mul_nonneg (by positivity) (p878zm_expSum_nonneg _ (by positivity))
  have hz (m : ℕ) (hm : 1 ≤ m) : 1 ≤ (H*L^α)*(((2*m+1:ℕ):ℝ)*x^m)^α := by
    have hf : 0 < (m.factorial:ℝ) := by positivity
    have hb : 0 ≤ p878zm_tailBound A R m := by
      unfold p878zm_tailBound
      exact mul_nonneg hL (by positivity)
    have ht := p878zm_diag_lower A β R 1 hA hβ hβA hR.le _ _ (p878zm_fact_weights (2*α) (by positivity)) _ h m hm
    rw [max_eq_right hb] at ht
    have hh := ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb (p878zn_central_tail A R hA hR.le m) hα.le) hH)
    change 1/(m.factorial:ℝ)^(2*α) ≤ H*(L*(((2*m+1:ℕ):ℝ)*x^m/(m.factorial:ℝ)^2))^α at hh
    rw [Real.mul_rpow hL (by positivity), Real.div_rpow (by positivity) (by positivity),
      p878zm_pow_rpow _ hf.le 2 α] at hh
    have he : (((m.factorial:ℝ)^α)^2) = (m.factorial:ℝ)^(2*α) := by
      rw [pow_two, ← Real.rpow_add hf]; congr 1; ring
    rw [he] at hh
    have hfa : 0 < (m.factorial:ℝ)^(2*α) := by positivity
    have hh' := (div_le_iff₀ hfa).mp hh
    apply hh'.trans_eq
    field_simp
  have hxnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg hx]; exact hx1
  have hsum := (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 hxnorm).tendsto_atTop_zero
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hx hx1
  have hlim : Tendsto (fun m : ℕ => (((2*m+1:ℕ):ℝ)*x^m)) atTop (𝓝 0) := by
    have hh := (hsum.const_mul (2:ℝ)).add hpow
    rw [mul_zero,zero_add] at hh
    convert hh using 1
    funext m
    push_cast
    simp only [pow_one]
    ring
  have hc := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hlim
  rw [Real.zero_rpow hα.ne'] at hc
  have ht := hc.const_mul (H*L^α)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (1/2) (by norm_num))
  have ht' := hN (N+1) (by omega)
  rw [Real.dist_eq,sub_zero] at ht'
  change |(H*L^α)*(((2*(N+1)+1:ℕ):ℝ)*x^(N+1))^α| < 1/2 at ht'
  linarith [hz (N+1) (by omega),le_abs_self ((H*L^α)*(((2*(N+1)+1:ℕ):ℝ)*x^(N+1))^α)]

end
end Lanzarini
