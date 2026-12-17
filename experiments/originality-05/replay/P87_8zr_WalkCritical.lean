import P87_8zr_WalkTail
namespace Lanzarini
noncomputable section
open scoped Topology
open Filter
theorem p878zr_no_critical_walk_if (t R α H : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hR : 0 < R)
    (hr : R < 1) (hα : 0 < α) (hH : 0 ≤ H)
    (hpath : ∀ m s, p878zr_bumpTerm t R m (2*m+s) ≤ p878zr_walkBound R m s) :
    ¬ ∀ m : ℕ, 1 ≤ m → t/(m.factorial:ℝ)^(2*α) ≤ H*(p878zr_bumpDist t R m)^α := by
  intro h
  let x : ℝ := R^2
  let L : ℝ := 2*p878zr_expSum (24*R)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := by dsimp [x]; nlinarith [sq_nonneg (R-1), mul_pos (show 0 < R by positivity) (show 0 < 1-R by linarith)]
  have hL : 0 ≤ L := mul_nonneg (by positivity) (p878zr_expSum_nonneg _ (by positivity))
  have hz (m : ℕ) (hm : 1 ≤ m)  : t ≤ (H*L^α)*((2*(m:ℝ)+1)^2*x^m)^α := by
    have hf : 0 < (m.factorial:ℝ) := by positivity
    have hD : 0 ≤ p878zr_bumpDist t R m := tsum_nonneg (p878zr_bump_nonneg t R hR.le m)
    have htail : p878zr_bumpDist t R m ≤ L*(2*(m:ℝ)+1)^2*(x^m/(m.factorial:ℝ)^2) := by
      refine (p878zr_walk_tail_if t R hR.le m (hpath m)).trans_eq ?_
      dsimp [L,x]
      rw [←pow_mul]
      ring
    have hh := (h m hm).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD htail hα.le) hH)
    change t/(m.factorial:ℝ)^(2*α) ≤ H*(L*(2*(m:ℝ)+1)^2*(x^m/(m.factorial:ℝ)^2))^α at hh
    rw [show L*(2*(m:ℝ)+1)^2*(x^m/(m.factorial:ℝ)^2) =
      L*((2*(m:ℝ)+1)^2*x^m/(m.factorial:ℝ)^2) by ring] at hh
    rw [Real.mul_rpow hL (by positivity), Real.div_rpow (by positivity) (by positivity),
      p878zr_pow_rpow _ hf.le 2 α] at hh
    have he : (((m.factorial:ℝ)^α)^2) = (m.factorial:ℝ)^(2*α) := by
      rw [pow_two, ← Real.rpow_add hf]; congr 1; ring
    rw [he] at hh
    have hfa : 0 < (m.factorial:ℝ)^(2*α) := by positivity
    have hh' := (div_le_iff₀ hfa).mp hh
    apply hh'.trans_eq
    field_simp
  have hxnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg hx]; exact hx1
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 hxnorm).tendsto_atTop_zero
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 2 hxnorm).tendsto_atTop_zero
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hx hx1
  have hlim : Tendsto (fun m : ℕ => (2*(m:ℝ)+1)^2*x^m) atTop (𝓝 0) := by
    have hh := ((h2.const_mul (4:ℝ)).add (h1.const_mul (4:ℝ))).add hpow
    simp only [mul_zero,add_zero] at hh
    convert hh using 1
    funext m
    ring
  have hc := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hlim
  rw [Real.zero_rpow hα.ne'] at hc
  have ht := hc.const_mul (H*L^α)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (t/2) (by positivity))
  have ht' := hN (N+1) (by omega)
  rw [Real.dist_eq,sub_zero] at ht'
  change |(H*L^α)*((2*((N+1:ℕ):ℝ)+1)^2*x^(N+1))^α| < t/2 at ht'
  linarith [hz (N+1) (by omega),le_abs_self ((H*L^α)*((2*((N+1:ℕ):ℝ)+1)^2*x^(N+1))^α)]


end
end Lanzarini
