import P87_8zn_LocalPairs
import P87_8zn_Critical
import P87_8zn_GainGrowth
namespace Lanzarini
noncomputable section

theorem p878zn_fact_global_exponent_necessary (A β R p H α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (hp : 0 ≤ p) (hH : 0 ≤ H)
    (h : p878zm_modulusFor A β R (p878zm_fact p) (p878zm_fact p) (fun t => H*(max 0 t)^α)) :
    α ≤ min 1 (p/2) := by
  apply le_min
  · by_contra! hh
    exact p878zn_no_superlinear_holder A β R 1 H α hA hβ hβA hR.le hH hh _ _ (p878zm_fact_weights p hp) h
  · by_contra! hh
    exact p878zm_no_fact_holder A β R p H α hA hβ hβA hR hp hH hh h

theorem p878zn_fact_disc_exponent_necessary (A β R p H α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (hp : 0 ≤ p) (hH : 0 ≤ H)
    (h : p878zm_discModulusFor A β R (p878zm_fact p) (p878zm_fact p) (fun t => H*(max 0 t)^α)) :
    α ≤ min 1 (p/2) :=
  p878zn_fact_global_exponent_necessary A β R p H α hA hβ hβA hR hp hH
    (p878zm_disc_to_taylor A β R hA hβ hR.le _ _ _ h)

theorem p878zn_fact_disc_critical_extended (A β R α H : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (hr : 12*A*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ¬ p878zm_discModulusFor A β R (p878zm_fact (2*α)) (p878zm_fact (2*α))
      (fun t => H*(max 0 t)^α) :=
  fun h => p878zn_no_fact_critical_extended_radius A β R α H hA hβ hβA hR hr hα hH
    (p878zm_disc_to_taylor A β R hA hβ hR.le _ _ _ h)

theorem p878zn_fact_disc_critical_p_gt_two (A β R p H : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R) (hH : 0 ≤ H) (hp : 2 < p) :
    ¬ p878zm_discModulusFor A β R (p878zm_fact p) (p878zm_fact p) (fun t => H*(max 0 t)^(p/2)) :=
  fun h => p878zn_no_fact_superlinear_critical A β R p H hA hβ hβA hR hH hp
    (p878zm_disc_to_taylor A β R hA hβ hR _ _ _ h)

theorem p878zn_physical_gain_lower (R : ℝ) (hR : 0 < R) (m : ℕ) :
    (3:ℝ)^((m+1)*m)*(2/R^2) ≤ p878zl_gain 1 1 R m := by
  unfold p878zl_gain
  have hh := p878zn_gain_quadratic_lower (2*(m+1)+2) (m+1) (by omega) (by omega) (by omega)
    (fun j => R^(2*j)) (fun j => R^(2*j)) (fun j _ _ => by positivity)
  simpa using hh
end
end Lanzarini
