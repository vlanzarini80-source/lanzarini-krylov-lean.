import P87_8zn_LocalFactorial
import P87_8zn_Superlinear
namespace Lanzarini
noncomputable section

-- In the single-diagonal family the weighted supremum reduces to that site.
theorem p878zn_single_diag_distance (A β W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (w v a b c d : ℕ → ℝ) (hw : p878zl_weights W w v)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (hd : ∀ n, n ≠ m → a n=c n) (he : b=d) :
    p878zl_paramDist w v a b c d = w m*|a m-c m| := by
  apply le_antisymm
  · apply (p878zl_param_le_iff A β W hA hβ w v a b c d hw ha hc _).mpr
    have h0 : 0 ≤ w m*|a m-c m| := mul_nonneg (hw.2.1 m).1.le (abs_nonneg _)
    constructor
    · intro n
      by_cases hn : n=m
      · simp [hn]
      · simp [hd n hn,h0]
    · intro n
      simp [he,h0]
  · exact ((p878zl_param_le_iff A β W hA hβ w v a b c d hw ha hc _).mp le_rfl).1 m

theorem p878zn_single_diag_factorial_holder (A β R p α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1) (hp : 2*α < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c d : ℕ → ℝ, p878zl_admissible A β a b → p878zl_admissible A β c d →
      ∀ m : ℕ, 1 ≤ m → (∀ n, n ≠ m → a n=c n) → b=d →
      p878zl_paramDist (p878zm_fact p) (p878zm_fact p) a b c d ≤ C*(p878zl_dataDist R a b c d)^α := by
  obtain ⟨C,hC,h⟩ := p878zn_local_factorial_holder A β R p α hA hβ hR hα hα1 hp
  refine ⟨C,hC,?_⟩
  intro a b c d ha hc m hm hd he
  rw [p878zn_single_diag_distance A β 1 hA hβ _ _ a b c d (p878zm_fact_weights p (by linarith)) ha hc m hd he]
  exact h a b c d ha hc m hm (fun n hn => hd n (by omega)) (fun n _ => congrFun he n)

-- At the critical exponent, if βR is sufficiently large, there is an
-- attainable bound on isolated diagonal perturbations. This does not
-- settle the full inverse map on simultaneous perturbations.
theorem p878zn_single_diag_critical_large_radius (A β R α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1)
    (hr : 2 ≤ (β*R)^2) :
    ∀ a b c d : ℕ → ℝ, p878zl_admissible A β a b → p878zl_admissible A β c d →
      ∀ m : ℕ, 1 ≤ m → (∀ n, n ≠ m → a n=c n) → b=d →
      p878zl_paramDist (p878zm_fact (2*α)) (p878zm_fact (2*α)) a b c d ≤
        (2*A)^(1-α)*4^α*(p878zl_dataDist R a b c d)^α := by
  intro a b c d ha hc m hm hd he
  rw [p878zn_single_diag_distance A β 1 hA hβ _ _ a b c d
    (p878zm_fact_weights (2*α) (by positivity)) ha hc m hd he]
  let G := (R^(2*m)*p878zg_diagScale β m)⁻¹
  let D := p878zl_dataDist R a b c d
  have hscale : 0 < R^(2*m)*p878zg_diagScale β m := mul_pos (by positivity) (p878zg_diagScale_pos β hβ m hm)
  have hG : 0 ≤ G := inv_nonneg.mpr hscale.le
  have hD : 0 ≤ D := p878zl_data_nonneg R hR.le a b c d
  have hlin : 2*(2*(m:ℝ)-1) ≤ 4*(2:ℝ)^m := by
    have hh : (m:ℝ)+1 ≤ (2:ℝ)^m := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=m))
    linarith
  have hcap : G ≤ 4*(m.factorial:ℝ)^2 := by
    have hinv : G = (2*(2*(m:ℝ)-1))*(m.factorial:ℝ)^2/((β*R)^2)^m := by
      unfold G p878zg_diagScale p878zg_D
      rw [show ((β*R)^2)^m = (β^m)^2*R^(2*m) by
        rw [←pow_mul,mul_pow,show 2*m=m*2 by omega,pow_mul,pow_mul]]
      field_simp
    rw [hinv]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (4*(2:ℝ)^m)*(m.factorial:ℝ)^2 := mul_le_mul_of_nonneg_right hlin (by positivity)
      _ ≤ (4*((β*R)^2)^m)*(m.factorial:ℝ)^2 := by gcongr
      _ = _ := by ring
  have hweight : p878zm_fact (2*α) m*G^α ≤ 4^α := by
    have hf : 0 < (m.factorial:ℝ) := by positivity
    have hh := Real.rpow_le_rpow hG hcap hα.le
    unfold p878zm_fact
    rw [one_div,mul_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity),p878zm_pow_rpow _ hf.le 2 α] at hh
    have ee : (((m.factorial:ℝ)^α)^2) = (m.factorial:ℝ)^(2*α) := by
      rw [pow_two,←Real.rpow_add hf]; congr 1; ring
    rwa [ee] at hh
  have hb : |a m-c m| ≤ D*G := by
    rw [show D*G=D/(R^(2*m)*p878zg_diagScale β m) by rfl]
    apply (le_div_iff₀ hscale).mpr
    rw [mul_comm]
    exact p878zn_diag_cell_lower A β R hA hβ hR a b c d ha hc m hm (fun n hn => hd n (by omega)) (fun n _ => congrFun he n)
  have hmin := le_min (p878zl_parameter_bounds A β hβ a b c d ha hc m).1 hb
  calc
    _ ≤ p878zm_fact (2*α) m*min (2*A) (D*G) := mul_le_mul_of_nonneg_left hmin (by unfold p878zm_fact; positivity)
    _ ≤ p878zm_fact (2*α) m*((2*A)^(1-α)*(D*G)^α) :=
      mul_le_mul_of_nonneg_left (p878zn_min_interpolation _ _ α (by positivity) (mul_nonneg hD hG) hα hα1) (by unfold p878zm_fact; positivity)
    _ = ((2*A)^(1-α)*D^α)*(p878zm_fact (2*α) m*G^α) := by rw [Real.mul_rpow hD hG]; ring
    _ ≤ ((2*A)^(1-α)*D^α)*4^α := mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by ring

end
end Lanzarini
