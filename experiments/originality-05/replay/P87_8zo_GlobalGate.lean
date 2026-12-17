import P87_8zo_Conditional
import P87_8zo_Critical
namespace Lanzarini
noncomputable section

-- Explicit sufficient gate: exponential gain in normalized jets, no claim
-- that the gate holds on the entire admissible class.
theorem p878zo_global_factorial_if_gain (A β R C B p α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hα : 0 < α) (hα1 : α ≤ 1) (hp : 2*α < p)
    (hgain : ∀ a b c d : ℕ → ℝ, p878zl_admissible A β a b → p878zl_admissible A β c d →
      ∀ m : ℕ, |a m-c m| ≤ p878zl_dataDist R a b c d*C*B^m*p878zo_normFactor m ∧
        |b (m+1)-d (m+1)| ≤ p878zl_dataDist R a b c d*C*B^(m+1)*p878zo_normFactor (m+1)) :
    ∃ H : ℝ, 0 ≤ H ∧ p878zm_modulusFor A β R (p878zm_fact p) (p878zm_fact p) (fun t => H*(max 0 t)^α) := by
  obtain ⟨L,hL,habs⟩ := p878zo_weight_absorb (4*B) α p (by positivity) hα hp
  let H := (2*A)^(1-α)*(C*B)^α*L
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H,hH,p878zm_holder_monotone H α hH hα.le,?_⟩
  intro a b c d ha hc
  let D := p878zl_dataDist R a b c d
  have hD : 0 ≤ D := p878zl_data_nonneg R hR.le a b c d
  change _ ≤ H*(max 0 D)^α
  rw [max_eq_right hD]
  apply (p878zl_param_le_iff A β 1 hA hβ _ _ a b c d (p878zm_fact_weights p (by linarith)) ha hc _).mpr
  have hrow (m : ℕ) :
      |a m-c m| ≤ (D*(C*B))*((4*B)^m*p878zo_normFactor m) ∧
      |b (m+1)-d (m+1)| ≤ (D*(C*B))*((4*B)^m*p878zo_normFactor m) := by
    obtain ⟨hd,he⟩ := hgain a b c d ha hc m
    have hh : B^m ≤ (4*B)^m := pow_le_pow_left₀ (by linarith) (by linarith) m
    have hF : 0 ≤ p878zo_normFactor m := by unfold p878zo_normFactor; positivity
    have hD' : 0 ≤ D*C := mul_nonneg hD hC
    constructor
    · refine hd.trans ?_
      calc
        _ ≤ D*C*(4*B)^m*p878zo_normFactor m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hD') hF
        _ ≤ D*C*(4*B)^m*p878zo_normFactor m*B := le_mul_of_one_le_right (by positivity) hB
        _ = _ := by ring
    · have hlin : ((m:ℝ)+1) ≤ (2:ℝ)^m := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=m))
      have hsq : ((m:ℝ)+1)^2 ≤ (4:ℝ)^m := by
        have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)+1) hlin 2
        convert hh using 1
        rw [←pow_mul,Nat.mul_comm m 2,pow_mul]
        norm_num
      have hfn : p878zo_normFactor (m+1) ≤ (4:ℝ)^m*p878zo_normFactor m := by
        unfold p878zo_normFactor
        rw [Nat.factorial_succ]
        push_cast
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      refine he.trans ?_
      calc
        _ ≤ D*C*B^(m+1)*((4:ℝ)^m*p878zo_normFactor m) :=
          mul_le_mul_of_nonneg_left hfn (by positivity)
        _ = _ := by rw [pow_succ,mul_pow]; ring
  have hh (m : ℕ) (e : ℝ) (he₀ : e≤2*A) (he₁ : e≤(D*(C*B))*((4*B)^m*p878zo_normFactor m)) :
      p878zm_fact p m*e ≤ H*D^α := by
    have hF : 0 ≤ (4*B)^m*p878zo_normFactor m := by unfold p878zo_normFactor; positivity
    have hw : 0 ≤ p878zm_fact p m := by unfold p878zm_fact; positivity
    calc
      _ ≤ p878zm_fact p m*min (2*A) ((D*(C*B))*((4*B)^m*p878zo_normFactor m)) :=
        mul_le_mul_of_nonneg_left (le_min he₀ he₁) hw
      _ ≤ p878zm_fact p m*((2*A)^(1-α)*((D*(C*B))*((4*B)^m*p878zo_normFactor m))^α) :=
        mul_le_mul_of_nonneg_left (p878zn_min_interpolation _ _ α (by positivity) (mul_nonneg (by positivity) hF) hα hα1) hw
      _ = ((2*A)^(1-α)*(C*B)^α*D^α)*(p878zm_fact p m*((4*B)^m*p878zo_normFactor m)^α) := by
        rw [Real.mul_rpow (by positivity) hF,Real.mul_rpow hD (by positivity)]
        ring
      _ ≤ ((2*A)^(1-α)*(C*B)^α*D^α)*L := mul_le_mul_of_nonneg_left (habs m) (by positivity)
      _ = _ := by dsimp [H]; ring
  exact ⟨fun m => hh m _ (p878zl_parameter_bounds A β hβ a b c d ha hc m).1 (hrow m).1,
    fun m => hh m _ (p878zl_parameter_bounds A β hβ a b c d ha hc m).2 (hrow m).2⟩

theorem p878zo_critical_disc_poly_radius (A β R α H : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (hr : 3*A*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ¬ p878zm_discModulusFor A β R (p878zm_fact (2*α)) (p878zm_fact (2*α)) (fun t => H*(max 0 t)^α) :=
  fun h => p878zo_no_fact_critical_poly_radius A β R α H hA hβ hβA hR hr hα hH
    (p878zm_disc_to_taylor A β R hA hβ hR.le _ _ _ h)

end
end Lanzarini
