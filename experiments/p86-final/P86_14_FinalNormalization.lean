import P86_13_PhysicalDominantSum
open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

-- General quotient estimate on the punctured neighborhood.
theorem p86_M_normalize (R V : ℝ → ℝ) (b A : ℝ) (n : ℕ)
    (hb : b ≠ 0)
    (hr : (fun t : ℝ => R t - A*t^(n+2)) =O[𝓝 0] (fun t : ℝ => t^(n+4)))
    (hv : (fun t : ℝ => V t - b^2*t^2) =O[𝓝 0] (fun t : ℝ => t^4)) :
    (fun t : ℝ => R t/(b^2*V t) - A/b^4*t^n)
      =O[𝓝[≠] 0] (fun t : ℝ => t^(n+2)) := by
  obtain ⟨C,hC,hCv⟩ := hv.exists_pos
  obtain ⟨E,hE,hEr⟩ := hr.exists_pos
  have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
  let d : ℝ := min 1 (b^2/(2*C))
  have hd : 0 < d := lt_min zero_lt_one (div_pos hb2 (by positivity))
  have hs : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ < d := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 :=
    eventually_mem_nhdsWithin
  apply IsBigO.of_bound ((E+|A/b^2| * C)/(b^4/2))
  filter_upwards [hCv.bound.filter_mono nhdsWithin_le_nhds,
    hEr.bound.filter_mono nhdsWithin_le_nhds, hs.filter_mono nhdsWithin_le_nhds, hn] with t ht hR hsmall hne
  have hsmall' : |t| < d := by
    simpa only [Real.norm_eq_abs] using hsmall
  have hd1 : d ≤ 1 := min_le_left _ _
  have hd2 : d ≤ b^2/(2*C) := min_le_right _ _
  have h1 : |t| ≤ 1 := (le_of_lt hsmall').trans hd1
  have h2 : |t| ≤ b^2/(2*C) := (le_of_lt hsmall').trans hd2
  have h3 : C* |t| ≤ b^2/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*C by positivity)).mp h2
    linarith
  have ht2 : |t| ^ 2 = t^2 := sq_abs t
  have ht4 : |t| ^ 4 = t^4 := by rw [show (4:ℕ)=2*2 by decide, pow_mul, ht2, ← pow_mul]
  simp only [Real.norm_eq_abs, abs_pow] at ht hR ⊢
  have hsmall4 : C* |t| ^ 4 ≤ b^2/2*t^2 := by
    have hh : C* |t| ^ 2 ≤ b^2/2 := by
      calc
        C* |t| ^ 2 = (C* |t|)* |t| := by ring
        _ ≤ C* |t| := mul_le_of_le_one_right (by positivity) h1
        _ ≤ _ := h3
    calc
      C* |t| ^ 4 = (C* |t| ^ 2)* |t| ^ 2 := by ring
      _ ≤ (b^2/2)* |t| ^ 2 := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by rw [ht2]
  have hV : b^2/2*t^2 ≤ V t := by
    have hh := (abs_le.mp (ht.trans hsmall4)).1
    linarith
  have hp : 0 < b^2/2*t^2 := mul_pos (by positivity) (sq_pos_of_ne_zero hne)
  have hvpos : 0 < V t := hp.trans_le hV
  rw [p86_T_normalization_identity _ _ _ _ _ _ hb hvpos.ne', abs_div,
    abs_of_nonneg (by positivity : 0 ≤ b^2*V t)]
  apply (div_le_iff₀ (show 0 < b^2*V t by positivity)).2
  have hnum : |(R t - A*t^(n+2)) - (A/b^2)*t^n*(V t-b^2*t^2)|
      ≤ (E+|A/b^2| * C)* |t| ^ (n+4) := by
    calc
      _ ≤ |R t - A*t^(n+2)| + |(A/b^2)*t^n*(V t-b^2*t^2)| := abs_sub _ _
      _ ≤ E* |t| ^ (n+4) + |A/b^2| * |t| ^ n*(C* |t| ^ 4) := by
        rw [abs_mul, abs_mul, abs_pow]
        exact add_le_add hR (mul_le_mul_of_nonneg_left ht (by positivity))
      _ = _ := by rw [pow_add]; ring
  apply hnum.trans
  have hD : b^4/2*t^2 ≤ b^2*V t := by
    calc
      _ = b^2*(b^2/2*t^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)
  calc
    _ = ((E+|A/b^2| * C)/(b^4/2))* |t| ^ (n+2)*(b^4/2*t^2) := by
      rw [show n+4 = (n+2)+2 by omega, pow_add, ht2]
      field_simp [hb]
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

-- The residual is even; this theorem exposes that property for
-- the actual coefficient, not for an assumed polynomial model.
theorem p86_M_residual_error_even (N : ℕ) (a b : Fin N → ℝ)
    (r : ℕ) (z : Fin N) (t : ℝ) :
    p86_R_residual N a b z (-t) - p86_L_total N a b r z*(-t)^(2*(r+4)) =
    p86_R_residual N a b z t - p86_L_total N a b r z*t^(2*(r+4)) := by
  rw [p86_R_residual_even]
  rw [pow_mul, neg_sq, ← pow_mul]

#print axioms p86_M_normalize
#print axioms p86_M_residual_error_even
end
end Lanzarini
