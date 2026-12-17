import P87_8zm_Moduli
namespace Lanzarini
noncomputable section
open scoped Topology
open Filter

theorem p878zm_pow_rpow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (α : ℝ) :
    (x^n)^α = (x^α)^n := by
  calc
    (x^n)^α = (x^(n:ℝ))^α := by rw [Real.rpow_natCast]
    _ = x^((n:ℝ)*α) := (Real.rpow_mul hx _ _).symm
    _ = x^(α*(n:ℝ)) := by rw [mul_comm (n:ℝ) α]
    _ = (x^α)^(n:ℝ) := Real.rpow_mul hx _ _
    _ = _ := Real.rpow_natCast _ _

theorem p878zm_no_geom_holder (A β R W ρ H α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hH : 0 ≤ H) (hα : 0 < α)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v)
    (hl : ∀ m, ρ^m ≤ w m) :
    ¬ p878zm_modulusFor A β R w v (fun t => H*(max 0 t)^α) := by
  intro h
  let q := (ρ/2)^(α⁻¹)
  have hq : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  have hq1 : q ≤ 1 := by
    dsimp [q]
    calc
      _ ≤ (1:ℝ)^(α⁻¹) := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = 1 := Real.one_rpow _
  have hqa : q^α = ρ/2 := by
    dsimp [q]
    exact Real.rpow_inv_rpow (by positivity) hα.ne'
  let L := (2*A*(1+A))*p878zm_expSum (24*A*R)*p878zm_expSum (24*A*R/q)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (mul_nonneg (by positivity) (p878zm_expSum_nonneg _ (by positivity)))
      (p878zm_expSum_nonneg _ (by positivity))
  have hb (m : ℕ) : 0 ≤ p878zm_tailBound A R m := by
    unfold p878zm_tailBound
    exact mul_nonneg (mul_nonneg (by positivity) (p878zm_expSum_nonneg _ (by positivity))) (by positivity)
  have hh (m : ℕ) (hm : 1 ≤ m) : 1 ≤ (H*L^α)*(1/2:ℝ)^m := by
    have hg : p878zm_tailBound A R m ≤ L*q^m := p878zm_tail_geometric A R q hA hR hq hq1 m
    have ht := p878zm_diag_lower A β R W hA hβ hβA hR w v hw _ h m hm
    rw [max_eq_right (hb m)] at ht
    have he := (hl m).trans (ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb m) hg hα.le) hH))
    rw [Real.mul_rpow hL (pow_nonneg hq.le _), p878zm_pow_rpow q hq.le m α, hqa, div_pow] at he
    have hp : 0 < ρ^m := by positivity
    rw [show (1/2:ℝ)^m = 1/(2:ℝ)^m by rw [div_pow,one_pow]]
    apply (le_of_mul_le_mul_left ?_ hp)
    calc
      ρ^m*1 = ρ^m := mul_one _
      _ ≤ H*(L^α*(ρ^m/(2:ℝ)^m)) := he
      _ = _ := by ring
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).const_mul (H*L^α)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (1/2) (by norm_num))
  have ht' := hN (N+1) (by omega)
  rw [Real.dist_eq,sub_zero] at ht'
  linarith [hh (N+1) (by omega),le_abs_self ((H*L^α)*(1/2:ℝ)^(N+1))]

theorem p878zm_poly_geom_lower (p n : ℕ) :
    (1/(2:ℝ)^p)^n ≤ p878zm_poly p n := by
  have hn : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=n))
  unfold p878zm_poly
  rw [div_pow,one_pow,←pow_mul,mul_comm p n,pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hn _)

end
end Lanzarini
