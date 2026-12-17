import P87_8zm_Obstruction
namespace Lanzarini
noncomputable section
open scoped Topology
open Filter

theorem p878zm_fact_tail (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) (m : ℕ) :
    p878zm_tailBound A R m ≤
      ((2*A*(1+A))*p878zm_expSum (24*A*R))*(((24*A*R)^2)^m/((m.factorial:ℝ)^2)) := by
  have hh := p878zm_factorial_product m m
  rw [←two_mul,←pow_two] at hh
  unfold p878zm_tailBound
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hh)
    (mul_nonneg (by positivity) (p878zm_expSum_nonneg _ (by positivity)))

theorem p878zm_no_fact_holder (A β R p H α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (hp : 0 ≤ p) (hH : 0 ≤ H) (hα : p/2 < α) :
    ¬ p878zm_modulusFor A β R (p878zm_fact p) (p878zm_fact p) (fun t => H*(max 0 t)^α) := by
  intro h
  have ha : 0 < α := by linarith
  let s : ℝ := 2*α-p
  have hs : 0 < s := by dsimp [s]; linarith
  let x : ℝ := (24*A*R)^2
  let L : ℝ := (2*A*(1+A))*p878zm_expSum (24*A*R)
  let y : ℝ := (x^α)^(s⁻¹)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hL : 0 ≤ L := mul_nonneg (by positivity) (p878zm_expSum_nonneg _ (by positivity))
  have hys : y^s = x^α := Real.rpow_inv_rpow (by positivity) hs.ne'
  have hz (m : ℕ) (hm : 1 ≤ m) : 1 ≤ (H*L^α)*(y^m/(m.factorial:ℝ))^s := by
    have hf : 0 < (m.factorial:ℝ) := by positivity
    have hb : 0 ≤ p878zm_tailBound A R m := by
      unfold p878zm_tailBound
      exact mul_nonneg hL (by positivity)
    have ht := p878zm_diag_lower A β R 1 hA hβ hβA hR.le _ _ (p878zm_fact_weights p hp) _ h m hm
    rw [max_eq_right hb] at ht
    have hh := ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb (p878zm_fact_tail A R hA hR.le m) ha.le) hH)
    change 1/(m.factorial:ℝ)^p ≤ H*(L*(x^m/(m.factorial:ℝ)^2))^α at hh
    rw [Real.mul_rpow hL (by positivity), Real.div_rpow (by positivity) (by positivity),
      p878zm_pow_rpow x hx m α, p878zm_pow_rpow _ hf.le 2 α] at hh
    have he : (((m.factorial:ℝ)^α)^2) = (m.factorial:ℝ)^(2*α) := by
      rw [pow_two, ← Real.rpow_add hf]; congr 1; ring
    rw [he] at hh
    rw [Real.div_rpow (by positivity) hf.le, p878zm_pow_rpow y hy m s, hys, Real.rpow_sub hf]
    have hfp : 0 < (m.factorial:ℝ)^p := by positivity
    have hfa : 0 < (m.factorial:ℝ)^(2*α) := by positivity
    have h' := (div_le_iff₀ hfp).mp hh
    apply h'.trans_eq
    dsimp only [s]
    field_simp
    <;> ring
  have ht := (Real.summable_pow_div_factorial y).tendsto_atTop_zero
  have hc := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.comp ht
  rw [Real.zero_rpow hs.ne'] at hc
  have hd := hc.const_mul (H*L^α)
  rw [mul_zero] at hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hd (1/2) (by norm_num))
  have ht' := hN (N+1) (by omega)
  rw [Real.dist_eq,sub_zero] at ht'
  change |(H*L^α)*(y^(N+1)/((N+1).factorial:ℝ))^s| < 1/2 at ht'
  linarith [hz (N+1) (by omega),le_abs_self ((H*L^α)*(y^(N+1)/((N+1).factorial:ℝ))^s)]

end
end Lanzarini
