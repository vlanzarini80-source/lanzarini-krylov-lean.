import P87_8zm_Obstruction
namespace Lanzarini
noncomputable section

theorem p878zm_no_poly_holder (A β R H α : ℝ) (p : ℕ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (hH : 0 ≤ H) (hα : 0 < α) :
    ¬ p878zm_modulusFor A β R (p878zm_poly p) (p878zm_poly p) (fun t => H*(max 0 t)^α) :=
  p878zm_no_geom_holder A β R 1 (1/(2:ℝ)^p) H α hA hβ hβA hR (by positivity)
    (by apply (div_le_iff₀ (by positivity)).mpr; simpa using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : 1 ≤ (2:ℝ)^p))
    hH hα _ _ (p878zm_poly_weights p) (p878zm_poly_geom_lower p)

theorem p878zm_no_exp_holder (A β R q H α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (hq : 0 < q) (hq1 : q ≤ 1) (hH : 0 ≤ H) (hα : 0 < α) :
    ¬ p878zm_modulusFor A β R (p878zm_geom q) (p878zm_geom q) (fun t => H*(max 0 t)^α) :=
  p878zm_no_geom_holder A β R 1 q H α hA hβ hβA hR hq hq1 hH hα _ _
    (p878zm_geom_weights q hq hq1) (fun _ => le_rfl)

end
end Lanzarini
