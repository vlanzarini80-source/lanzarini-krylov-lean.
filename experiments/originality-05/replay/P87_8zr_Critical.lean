import P87_8zr_Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
namespace Lanzarini
noncomputable section
open scoped Topology
open Filter
theorem p878zr_pow_rpow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (α : ℝ) :
    (x^n)^α = (x^α)^n := by
  calc
    (x^n)^α = (x^(n:ℝ))^α := by rw [Real.rpow_natCast]
    _ = x^((n:ℝ)*α) := (Real.rpow_mul hx _ _).symm
    _ = x^(α*(n:ℝ)) := by rw [mul_comm (n:ℝ) α]
    _ = (x^α)^(n:ℝ) := Real.rpow_mul hx _ _
    _ = _ := Real.rpow_natCast _ _


-- At the critical exponent, a sufficiently small fixed radius already
-- rules out the Hölder bound; no claim for arbitrary R at equality.
theorem p878zr_no_critical_unit_small (t R α H : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hR : 0 < R)
    (hr : (2+t)*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ¬ ∀ m : ℕ, 1 ≤ m → t/(m.factorial:ℝ)^(2*α) ≤ H*(p878zr_bumpDist t R m)^α := by
  intro h
  let x : ℝ := ((2+t)*R)^2
  let L : ℝ := 4*p878zr_expSum (8*(2+t)*R)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x < 1 := by dsimp [x]; nlinarith [sq_nonneg ((2+t)*R-1), mul_pos (show 0 < (2+t)*R by positivity) (show 0 < 1-(2+t)*R by linarith)]
  have hL : 0 ≤ L := mul_nonneg (by positivity) (p878zr_expSum_nonneg _ (by positivity))
  have hz (m : ℕ) (hm : 1 ≤ m)  : t ≤ (H*L^α)*((2*(m:ℝ)+1)^3*x^m)^α := by
    have hf : 0 < (m.factorial:ℝ) := by positivity
    have hD : 0 ≤ p878zr_bumpDist t R m := tsum_nonneg (p878zr_bump_nonneg t R hR.le m)
    have hh := (h m hm).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD (p878zr_small_sharp_tail t R ht0.le ht1 hR.le m hm) hα.le) hH)
    change t/(m.factorial:ℝ)^(2*α) ≤ H*(L*(2*(m:ℝ)+1)^3*(x^m/(m.factorial:ℝ)^2))^α at hh
    rw [show L*(2*(m:ℝ)+1)^3*(x^m/(m.factorial:ℝ)^2) =
      L*((2*(m:ℝ)+1)^3*x^m/(m.factorial:ℝ)^2) by ring] at hh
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
  have h3 := (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 3 hxnorm).tendsto_atTop_zero
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hx hx1
  have hlim : Tendsto (fun m : ℕ => (2*(m:ℝ)+1)^3*x^m) atTop (𝓝 0) := by
    have hh := (((h3.const_mul (8:ℝ)).add (h2.const_mul (12:ℝ))).add (h1.const_mul (6:ℝ))).add hpow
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
  change |(H*L^α)*((2*((N+1:ℕ):ℝ)+1)^3*x^(N+1))^α| < t/2 at ht'
  linarith [hz (N+1) (by omega),le_abs_self ((H*L^α)*((2*((N+1:ℕ):ℝ)+1)^3*x^(N+1))^α)]

theorem p878zr_no_critical_unit (R α H : ℝ) (hR : 0 < R)
    (hr : 2*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ¬ ∀ m : ℕ, 1 ≤ m → t/(m.factorial:ℝ)^(2*α) ≤ H*(p878zr_bumpDist t R m)^α := by
  let t := min 1 ((1-2*R)/(2*R))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hx : t ≤ (1-2*R)/(2*R) := min_le_right _ _
  have hy := (le_div_iff₀ (show 0 < 2*R by positivity)).mp hx
  exact ⟨t,ht,ht1,p878zr_no_critical_unit_small t R α H ht ht1 hR (by nlinarith) hα hH⟩

-- The physical rescaling bound from zp is an upper envelope for the
-- full analytic data after beta dilation. Even that upper envelope fails.
theorem p878zr_no_critical_scaled (β R α H : ℝ) (hβ : 0 < β) (hR : 0 < R)
    (hr : 2*β*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ¬ ∀ m : ℕ, 1 ≤ m →
        β*t/(m.factorial:ℝ)^(2*α) ≤ H*(max 1 β*p878zr_bumpDist t (β*R) m)^α := by
  let C := H*(max 1 β)^α/β
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨t,ht,ht1,hh⟩ := p878zr_no_critical_unit (β*R) α C (by positivity) (by linarith) hα hC
  refine ⟨t,ht,ht1,?_⟩
  intro h
  apply hh
  intro m hm
  have hD : 0 ≤ p878zr_bumpDist t (β*R) m := tsum_nonneg (p878zr_bump_nonneg t (β*R) (by positivity) m)
  have he := h m hm
  rw [Real.mul_rpow (by positivity) hD] at he
  apply (le_of_mul_le_mul_right ?_ hβ)
  calc
    (t/(m.factorial:ℝ)^(2*α))*β = β*t/(m.factorial:ℝ)^(2*α) := by ring
    _ ≤ _ := he
    _ = C*(p878zr_bumpDist t (β*R) m)^α*β := by dsimp [C]; field_simp

end
end Lanzarini
