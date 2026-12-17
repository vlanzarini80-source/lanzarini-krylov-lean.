import P87_8zn_Interpolation
import P87_8zm_Factorial
namespace Lanzarini
noncomputable section

-- Physical semi-infinite, first diagonal at depth m, exact common prefix.
theorem p878zn_diag_cell_lower (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (hm : 1 ≤ m) (hdiag : ∀ n, n < m → a n=c n) (hedge : ∀ n, n ≤ m → b n=d n) :
    (R^(2*m)*p878zg_diagScale β m)*|a m-c m| ≤ p878zl_dataDist R a b c d := by
  let M := 2*m+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let aa : Fin M → ℝ := fun i => a i.val
  let cc : Fin M → ℝ := fun i => c i.val
  let bb := p878_finB M b
  let dd := p878_finB M d
  have hmM : m < M := by dsimp [M]; omega
  obtain ⟨hk,hq⟩ := p878zl_cut A β hA hβ a b ha M z rfl (2*m) (by dsimp [M]; omega)
  obtain ⟨hk',hq'⟩ := p878zl_cut A β hA hβ c d hc M z rfl (2*m) (by dsimp [M]; omega)
  have he := p878zi_diag_adaptive_exact aa cc bb dd z rfl ha.1 hc.1 m hm hmM
    (fun i hi => hdiag i.val hi) (fun i hi => hedge (i.val+1) (by omega))
  have hs := p878zi_diagScale_ge bb β hβ m hm hmM (fun i hi => (ha.2.2 (i.val+1)).1)
  have hh : p878zg_diagScale β m*|a m-c m| ≤ |p878zl_dataQ a b c d (2*m)| := by
    unfold p878zl_dataQ
    rw [hq,hq']
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans he.le
  calc
    _ = (p878zg_diagScale β m*|a m-c m|)*R^(2*m) := by ring
    _ ≤ |p878zl_dataQ a b c d (2*m)| *R^(2*m) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ _ := (p878zl_data_cell A β R hA hβ hR.le a b c d ha hc (2*m)).2

-- Factorial absorption of arbitrary fixed exponential factors.
theorem p878zn_factorial_absorption (x s : ℝ) (hx : 0 ≤ x) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, x^m/(m.factorial:ℝ)^s ≤ C := by
  let y := x^(s⁻¹)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hys : y^s=x := Real.rpow_inv_rpow hx hs.ne'
  refine ⟨(p878zm_expSum y)^s,Real.rpow_nonneg (p878zm_expSum_nonneg y hy) _,?_⟩
  intro m
  have h := Real.rpow_le_rpow (show 0 ≤ y^m/(m.factorial:ℝ) by positivity)
    (p878zm_expSum_ge y hy m) hs.le
  rwa [Real.div_rpow (by positivity) (by positivity),p878zm_pow_rpow y hy m s,hys] at h

theorem p878zn_local_gain_bound (β R p α : ℝ) (hβ : 0 < β) (hR : 0 < R)
    (hα : 0 < α) (hp : 2*α < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      p878zm_fact p m*((R^(2*m)*p878zg_diagScale β m)⁻¹)^α ≤ C := by
  let x : ℝ := 2/(β*R)^2
  let s : ℝ := p-2*α
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hs : 0 < s := by dsimp [s]; linarith
  obtain ⟨C,hC,hbound⟩ := p878zn_factorial_absorption (x^α) s (by positivity) hs
  refine ⟨4^α*C,mul_nonneg (by positivity) hC,?_⟩
  intro m hm
  have hf : 0 < (m.factorial:ℝ) := by positivity
  have hscale : 0 < R^(2*m)*p878zg_diagScale β m := mul_pos (by positivity) (p878zg_diagScale_pos β hβ m hm)
  have hlin : 2*(2*(m:ℝ)-1) ≤ 4*(2:ℝ)^m := by
    have hh : (m:ℝ)+1 ≤ (2:ℝ)^m := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=m))
    linarith
  have hinv : (R^(2*m)*p878zg_diagScale β m)⁻¹ =
      (2*(2*(m:ℝ)-1))*(m.factorial:ℝ)^2/((β*R)^2)^m := by
    unfold p878zg_diagScale p878zg_D
    rw [show ((β*R)^2)^m = (β^m)^2*R^(2*m) by
      rw [←pow_mul,mul_pow,show 2*m=m*2 by omega,pow_mul,pow_mul]]
    field_simp
    <;> ring
  have hupper : (R^(2*m)*p878zg_diagScale β m)⁻¹ ≤ 4*x^m*(m.factorial:ℝ)^2 := by
    rw [hinv]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hlin (sq_nonneg (m.factorial:ℝ))
    apply hh.trans_eq
    dsimp [x]
    rw [div_pow]
    field_simp
    <;> ring
  have hh := Real.rpow_le_rpow (inv_nonneg.mpr hscale.le) hupper hα.le
  unfold p878zm_fact
  calc
    _ ≤ 1/(m.factorial:ℝ)^p*(4*x^m*(m.factorial:ℝ)^2)^α := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 4^α*((x^α)^m/(m.factorial:ℝ)^s) := by
      rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
        p878zm_pow_rpow x hx m α, p878zm_pow_rpow _ hf.le 2 α]
      have he : (((m.factorial:ℝ)^α)^2) = (m.factorial:ℝ)^(2*α) := by
        rw [pow_two,←Real.rpow_add hf]; congr 1; ring
      rw [he]
      dsimp [s]
      rw [Real.rpow_sub hf]
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound m) (by positivity)

-- Attainability for the first differing diagonal, not an unrestricted
-- inverse estimate: prefix equality is essential.
theorem p878zn_local_factorial_holder (A β R p α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1) (hp : 2*α < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c d : ℕ → ℝ, p878zl_admissible A β a b → p878zl_admissible A β c d →
      ∀ m : ℕ, 1 ≤ m → (∀ n, n < m → a n=c n) → (∀ n, n ≤ m → b n=d n) →
      p878zm_fact p m*|a m-c m| ≤ C*(p878zl_dataDist R a b c d)^α := by
  obtain ⟨C,hC,hgain⟩ := p878zn_local_gain_bound β R p α hβ hR hα hp
  refine ⟨(2*A)^(1-α)*C,mul_nonneg (by positivity) hC,?_⟩
  intro a b c d ha hc m hm hd he
  let G := (R^(2*m)*p878zg_diagScale β m)⁻¹
  let D := p878zl_dataDist R a b c d
  have hscale : 0 < R^(2*m)*p878zg_diagScale β m := mul_pos (by positivity) (p878zg_diagScale_pos β hβ m hm)
  have hG : 0 ≤ G := inv_nonneg.mpr hscale.le
  have hD : 0 ≤ D := p878zl_data_nonneg R hR.le a b c d
  have hb : |a m-c m| ≤ D*G := by
    rw [show D*G=D/(R^(2*m)*p878zg_diagScale β m) by rfl]
    apply (le_div_iff₀ hscale).mpr
    rw [mul_comm]
    exact p878zn_diag_cell_lower A β R hA hβ hR a b c d ha hc m hm hd he
  have hmin := le_min (p878zl_parameter_bounds A β hβ a b c d ha hc m).1 hb
  calc
    _ ≤ p878zm_fact p m*min (2*A) (D*G) := mul_le_mul_of_nonneg_left hmin (by unfold p878zm_fact; positivity)
    _ ≤ p878zm_fact p m*((2*A)^(1-α)*(D*G)^α) :=
      mul_le_mul_of_nonneg_left (p878zn_min_interpolation _ _ α (by positivity) (mul_nonneg hD hG) hα hα1) (by unfold p878zm_fact; positivity)
    _ = ((2*A)^(1-α)*D^α)*(p878zm_fact p m*G^α) := by rw [Real.mul_rpow hD hG]; ring
    _ ≤ ((2*A)^(1-α)*D^α)*C := mul_le_mul_of_nonneg_left (hgain m hm) (by positivity)
    _ = _ := by ring

end
end Lanzarini
