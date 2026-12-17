import P87_8zm_Optimal
namespace Lanzarini
noncomputable section

theorem p878zm_holder_monotone (H α : ℝ) (hH : 0 ≤ H) (hα : 0 ≤ α) :
    Monotone (fun t : ℝ => H*(max 0 t)^α) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_left _ _) (max_le_max le_rfl h) hα) hH

theorem p878zm_holder_taylor_exp_impossible (A β R q H α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (hq : 0 < q) (hq1 : q ≤ 1) (hH : 0 ≤ H) (hα : 0 < α) :
    ¬ (∀ a b c d : ℕ → ℝ, p878zl_admissible A β a b → p878zl_admissible A β c d →
      p878zl_paramDist (p878zm_geom q) (p878zm_geom q) a b c d ≤ H*(p878zl_dataDist R a b c d)^α) := by
  intro h
  apply p878zm_no_exp_holder A β R q H α hA hβ hβA hR hq hq1 hH hα
  refine ⟨p878zm_holder_monotone H α hH hα.le,?_⟩
  intro a b c d ha hc
  simpa only [max_eq_right (p878zl_data_nonneg R hR a b c d)] using h a b c d ha hc

theorem p878zm_holder_disc_poly_impossible (A β R H α : ℝ) (p : ℕ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (hH : 0 ≤ H) (hα : 0 < α) :
    ¬ p878zm_discModulusFor A β R (p878zm_poly p) (p878zm_poly p) (fun t => H*(max 0 t)^α) :=
  fun h => p878zm_no_poly_holder A β R H α p hA hβ hβA hR hH hα
    (p878zm_disc_to_taylor A β R hA hβ hR _ _ _ h)

theorem p878zm_holder_disc_exp_impossible (A β R q H α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (hq : 0 < q) (hq1 : q ≤ 1) (hH : 0 ≤ H) (hα : 0 < α) :
    ¬ p878zm_discModulusFor A β R (p878zm_geom q) (p878zm_geom q) (fun t => H*(max 0 t)^α) :=
  fun h => p878zm_no_exp_holder A β R q H α hA hβ hβA hR hq hq1 hH hα
    (p878zm_disc_to_taylor A β R hA hβ hR _ _ _ h)

theorem p878zm_holder_disc_fact_impossible (A β R p H α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (hp : 0 ≤ p) (hH : 0 ≤ H) (hα : p/2 < α) :
    ¬ p878zm_discModulusFor A β R (p878zm_fact p) (p878zm_fact p) (fun t => H*(max 0 t)^α) :=
  fun h => p878zm_no_fact_holder A β R p H α hA hβ hβA hR hp hH hα
    (p878zm_disc_to_taylor A β R hA hβ hR.le _ _ _ h)

end
end Lanzarini
