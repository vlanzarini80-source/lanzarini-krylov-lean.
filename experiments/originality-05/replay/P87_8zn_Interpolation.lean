import P87_8zn_Gain
namespace Lanzarini
noncomputable section

theorem p878zn_min_interpolation (B X α : ℝ) (hB : 0 < B) (hX : 0 ≤ X) (hα : 0 < α) (hα1 : α ≤ 1) :
    min B X ≤ B^(1-α)*X^α := by
  let z := min B X
  have hz : 0 ≤ z := le_min hB.le hX
  have hza : z^α ≤ X^α := Real.rpow_le_rpow hz (min_le_right _ _) hα.le
  have hzb : z^(1-α) ≤ B^(1-α) := Real.rpow_le_rpow hz (min_le_left _ _) (by linarith)
  have he : z = z^(1-α)*z^α := by
    by_cases h : z=0
    · simp [h,Real.zero_rpow hα.ne']
    · rw [←Real.rpow_add (lt_of_le_of_ne hz (Ne.symm h)),show 1-α+α=1 by ring,Real.rpow_one]
  rw [←show z=min B X by rfl,he]
  exact mul_le_mul hzb hza (Real.rpow_nonneg hz _) (Real.rpow_nonneg hB.le _)

-- A checkable sufficient condition on the true-depth gain. It is not
-- asserted that the condition holds for all factorial weights.
theorem p878zn_holder_criterion (A β R W C α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R) (hC : 0 ≤ C) (hα : 0 < α) (hα1 : α ≤ 1)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v)
    (hdiag : ∀ n, w n*(p878zl_gain A β R n)^α ≤ C)
    (hedge : ∀ n, v n*(p878zl_gain A β R n)^α ≤ C)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    p878zl_paramDist w v a b c d ≤ (2*A)^(1-α)*C*(p878zl_dataDist R a b c d)^α := by
  let D := p878zl_dataDist R a b c d
  have hD : 0 ≤ D := p878zl_data_nonneg R hR.le a b c d
  have hh (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (huc : ∀ n, u n*(p878zl_gain A β R n)^α ≤ C) (n : ℕ) :
      u n*min (2*A) (D*p878zl_gain A β R n) ≤ (2*A)^(1-α)*C*D^α := by
    have hg := p878zl_gain_nonneg A β R n
    calc
      _ ≤ u n*((2*A)^(1-α)*(D*p878zl_gain A β R n)^α) :=
        mul_le_mul_of_nonneg_left (p878zn_min_interpolation _ _ α (by positivity) (mul_nonneg hD hg) hα hα1) (hu n)
      _ = ((2*A)^(1-α)*D^α)*(u n*(p878zl_gain A β R n)^α) := by rw [Real.mul_rpow hD hg]; ring
      _ ≤ ((2*A)^(1-α)*D^α)*C := mul_le_mul_of_nonneg_left (huc n) (by positivity)
      _ = _ := by ring
  exact p878zm_weighted_envelope A β R W _ hA hβ hR w v a b c d hw ha hc
    (hh w (fun n => (hw.2.1 n).1.le) hdiag) (hh v (fun n => (hw.2.2 n).1.le) hedge)

-- In particular, factorial sufficiency reduces to a uniform gain estimate.
theorem p878zn_factorial_sufficient_if_gain (A β R p α C : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R) (hp : 0 ≤ p)
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hg : ∀ n, (p878zl_gain A β R n)^α ≤ C*(n.factorial:ℝ)^p)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    p878zl_paramDist (p878zm_fact p) (p878zm_fact p) a b c d ≤
      (2*A)^(1-α)*C*(p878zl_dataDist R a b c d)^α := by
  have hh (n : ℕ) : p878zm_fact p n*(p878zl_gain A β R n)^α ≤ C := by
    unfold p878zm_fact
    rw [one_div,mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (hg n)
  exact p878zn_holder_criterion A β R 1 C α hA hβ hR hC hα hα1 _ _ (p878zm_fact_weights p hp) hh hh a b c d ha hc

end
end Lanzarini
