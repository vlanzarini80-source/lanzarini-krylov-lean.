import P86_11_PhysicalVarianceParity
open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

theorem p86_J_variance_expansion (N : ℕ) (a b : Fin N → ℝ)
    (z : Fin N) (hz : z.val = 0) (hN : 2 ≤ N) :
    (fun t : ℝ => krylovVarianceAt N a b t (p86_G_e0 z) - b z^2*t^2)
      =O[𝓝 0] (fun t : ℝ => t^4) := by
  let X := p86_1_V N a b (p86_G_e0 z)
  have hx := p86_1_V_step N a b (p86_G_e0 z)
  have hs : ContDiff ℝ (4 : ℕ∞) (X 0) := by
    apply (contDiff_iff_iteratedDeriv (n := (4 : ℕ∞))).mpr
    constructor
    · intro k hk
      rw [show iteratedDeriv k (X 0) = X k from funext (p85_2_tower_iteratedDeriv X hx k)]
      exact continuous_iff_continuousAt.mpr fun t => (hx k t).continuousAt
    · intro k hk
      rw [show iteratedDeriv k (X 0) = X k from funext (p85_2_tower_iteratedDeriv X hx k)]
      intro t
      exact (hx k t).differentiableAt
  have ht := taylor_isLittleO (f := X 0) (n := 4) (x₀ := 0)
    (s := Set.univ) convex_univ (Set.mem_univ 0) hs.contDiffOn
  simp only [nhdsWithin_univ, sub_zero] at ht
  have hp (t : ℝ) : taylorWithinEval (X 0) 4 Set.univ 0 t =
      b z^2*t^2 + (X 4 0 / 24)*t^4 := by
    rw [taylor_within_apply]
    simp only [iteratedDerivWithin_univ, sub_zero]
    norm_num [Finset.sum_range_succ, p85_2_tower_iteratedDeriv X hx,
      X, p86_F_variance_initial_jet N a b z hz hN 0 (by omega),
      p86_F_variance_initial_jet N a b z hz hN 1 (by omega),
      p86_F_variance_initial_jet N a b z hz hN 2 (by omega),
      p86_F_variance_third_zero] <;> ring
  have hc : (fun t : ℝ => (X 4 0 / 24)*t^4) =O[𝓝 0] (fun t : ℝ => t^4) := by
    apply IsBigO.of_bound ‖X 4 0 / 24‖
    filter_upwards [] with t
    simp [norm_mul]
  have he : (fun t : ℝ => X 0 t - taylorWithinEval (X 0) 4 Set.univ 0 t) +
      (fun t : ℝ => (X 4 0 / 24)*t^4) =
      (fun t : ℝ => krylovVarianceAt N a b t (p86_G_e0 z) - b z^2*t^2) := by
    funext t
    simp only [Pi.add_apply, hp, X, p86_F_variance_zero_bridge]
    ring
  rw [← he]
  exact ht.isBigO.add hc

theorem p86_J_square_expansion (W : ℝ → ℂ) (c : ℂ) (n : ℕ)
    (h : (fun t : ℝ => W t - c*(t:ℂ)^n) =O[𝓝 0] (fun t : ℝ => t^(n+1))) :
    (fun t : ℝ => Complex.normSq (W t) - Complex.normSq c*t^(2*n))
      =O[𝓝 0] (fun t : ℝ => t^(2*n+1)) := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  apply IsBigO.of_bound (C*(C+2*‖c‖))
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht
    exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using ht)
  filter_upwards [hb.bound, hsmall] with t ht hs
  rw [← p86_T_monomial_square c n t]
  rw [Real.norm_eq_abs, ← Complex.sq_norm, ← Complex.sq_norm, sq_sub_sq, abs_mul]
  have he := abs_norm_sub_norm_le (W t) (c*(t:ℂ)^n)
  have hm : ‖c*(t:ℂ)^n‖ = ‖c‖*‖t‖^n := by simp [norm_mul, norm_pow]
  rw [norm_pow] at ht
  have hw : ‖W t‖ ≤ ‖W t - c*(t:ℂ)^n‖ + ‖c*(t:ℂ)^n‖ := by
    simpa using norm_add_le (W t - c*(t:ℂ)^n) (c*(t:ℂ)^n)
  have hp : ‖t‖^(n+1) ≤ ‖t‖^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hs
  have hsum : ‖W t‖ + ‖c*(t:ℂ)^n‖ ≤ (C+2*‖c‖)*‖t‖^n := by
    rw [hm] at hw ⊢
    have hh := ht.trans (mul_le_mul_of_nonneg_left hp hC.le)
    linarith
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖W t‖ + ‖c*(t:ℂ)^n‖)]
  change (‖W t‖ + ‖c*(t:ℂ)^n‖) * |‖W t‖ - ‖c*(t:ℂ)^n‖| ≤ C*(C+2*‖c‖)*‖t^(2*n+1)‖
  calc
    _ ≤ ((C+2*‖c‖)*‖t‖^n)*(C*‖t‖^(n+1)) :=
      mul_le_mul hsum (he.trans ht) (abs_nonneg _) (by positivity)
    _ = C*(C+2*‖c‖)*‖t^(2*n+1)‖ := by
      rw [norm_pow, show 2*n+1 = n+(n+1) by omega, pow_add]
      ring

theorem p86_J_sum_expansion {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (c : ι → ℝ) (n : ℕ)
    (h : ∀ i ∈ s, (fun t : ℝ => f i t - c i*t^n) =O[𝓝 0] (fun t : ℝ => t^(n+1))) :
    (fun t : ℝ => (∑ i ∈ s, f i t) - (∑ i ∈ s, c i)*t^n)
      =O[𝓝 0] (fun t : ℝ => t^(n+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply IsBigO.of_bound 0
    filter_upwards [] with t
    simp
  | @insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have he : (fun t : ℝ => (∑ j ∈ insert i s, f j t) -
        (∑ j ∈ insert i s, c j)*t^n) =
        (fun t : ℝ => f i t - c i*t^n) +
        (fun t : ℝ => (∑ j ∈ s, f j t) - (∑ j ∈ s, c j)*t^n) := by
      funext t
      simp only [Finset.sum_insert hi, Pi.add_apply]
      ring
    rw [he]
    exact h1.add h2

#print axioms p86_J_variance_expansion
#print axioms p86_J_square_expansion
#print axioms p86_J_sum_expansion
end
end Lanzarini
