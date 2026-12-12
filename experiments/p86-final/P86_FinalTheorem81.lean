import P86_15_ExplicitCoefficient
open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

theorem p86_final_real_taylor (X : ℕ → ℝ → ℝ)
    (hx : ∀ k t, HasDerivAt (X k) (X (k+1) t) t)
    (n : ℕ) (hz : ∀ k < n, X k 0 = 0) :
    (fun t : ℝ => X 0 t - X n 0 / (n.factorial : ℝ) * t^n)
      =O[𝓝 0] (fun t : ℝ => t^(n+1)) := by
  have hs : ContDiff ℝ ((n+1 : ℕ) : ℕ∞) (X 0) := by
    apply (contDiff_iff_iteratedDeriv (n := ((n+1 : ℕ) : ℕ∞))).mpr
    constructor
    · intro k hk
      rw [show iteratedDeriv k (X 0) = X k from funext (p85_2_tower_iteratedDeriv X hx k)]
      exact continuous_iff_continuousAt.mpr fun t => (hx k t).continuousAt
    · intro k hk
      rw [show iteratedDeriv k (X 0) = X k from funext (p85_2_tower_iteratedDeriv X hx k)]
      intro t
      exact (hx k t).differentiableAt
  have ht := taylor_isLittleO (f := X 0) (n := n+1) (x₀ := 0)
    (s := Set.univ) convex_univ (Set.mem_univ 0) hs.contDiffOn
  simp only [nhdsWithin_univ, sub_zero] at ht
  have hp (t : ℝ) : taylorWithinEval (X 0) (n+1) Set.univ 0 t =
      X n 0 / (n.factorial : ℝ) * t^n +
      X (n+1) 0 / ((n+1).factorial : ℝ) * t^(n+1) := by
    rw [taylor_within_apply]
    simp only [iteratedDerivWithin_univ, sub_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum : (∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹ * t^k) •
        iteratedDeriv k (X 0) 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [p85_2_tower_iteratedDeriv X hx, hz k (Finset.mem_range.mp hk), smul_zero]
    rw [hsum, zero_add, p85_2_tower_iteratedDeriv X hx, p85_2_tower_iteratedDeriv X hx]
    simp [smul_eq_mul, div_eq_mul_inv] <;> ring
  have hc : (fun t : ℝ => X (n+1) 0 / ((n+1).factorial : ℝ) * t^(n+1))
      =O[𝓝 0] (fun t : ℝ => t^(n+1)) := by
    apply IsBigO.of_bound ‖X (n+1) 0 / ((n+1).factorial : ℝ)‖
    filter_upwards [] with t
    simp [norm_mul]
  have he : (fun t : ℝ => X 0 t - taylorWithinEval (X 0) (n+1) Set.univ 0 t) +
      (fun t : ℝ => X (n+1) 0 / ((n+1).factorial : ℝ) * t^(n+1)) =
      (fun t : ℝ => X 0 t - X n 0 / (n.factorial : ℝ) * t^n) := by
    funext t
    simp only [Pi.add_apply, hp]
    ring
  rw [← he]
  exact ht.isBigO.add hc

theorem p86_final_monomial_unique (c : ℝ) (n : ℕ)
    (h : (fun t : ℝ => c*t^n) =O[𝓝 0] (fun t : ℝ => t^(n+1))) : c = 0 := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  by_contra hn
  have hc : 0 < |c| := abs_pos.mpr hn
  have hh : ∀ᶠ t : ℝ in 𝓝[≠] 0, |c| ≤ C * |t| := by
    filter_upwards [hb.bound.filter_mono nhdsWithin_le_nhds,
      (eventually_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0)] with t ht ht0
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ] at ht
    apply le_of_mul_le_mul_right _ (pow_pos (abs_pos.mpr ht0) n)
    calc
      |c| * |t| ^ n ≤ C * (|t| ^ n * |t|) := ht
      _ = (C * |t|) * |t| ^ n := by ring
  have hs : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < |c| / (2*C) := by
    have hpos : 0 < |c| / (2*C) := div_pos hc (by positivity)
    have hball : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Metric.ball (0:ℝ) (|c| / (2*C)) :=
      Metric.ball_mem_nhds (0:ℝ) hpos
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds] with t ht
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have hfalse : ∀ᶠ t : ℝ in 𝓝[≠] 0, False := by
    filter_upwards [hh,hs] with t ht hst
    have hlt := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hst
    nlinarith
  exact hfalse.exists.elim (fun _ hf => hf)

theorem p86_final_lower_jets (X : ℕ → ℝ → ℝ)
    (hx : ∀ k t, HasDerivAt (X k) (X (k+1) t) t)
    (n : ℕ) (h : X 0 =O[𝓝 0] (fun t : ℝ => t^n)) :
    ∀ k < n, X k 0 = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have ht := p86_final_real_taylor X hx k (fun j hj => ih j hj (by omega))
    have hh := h.trans (p86_L_power_weaken (k+1) n (by omega))
    have he : (fun t : ℝ => X k 0 / (k.factorial : ℝ)*t^k) =
        X 0 - (fun t : ℝ => X 0 t - X k 0 / (k.factorial : ℝ)*t^k) := by
      funext t
      simp only [Pi.sub_apply]
      ring
    have hc := p86_final_monomial_unique (X k 0 / (k.factorial : ℝ)) k
      (by rw [he]; exact hh.sub ht)
    exact (div_eq_zero_iff.mp hc).resolve_right (by positivity)

theorem p86_final_even_upgrade (X : ℕ → ℝ → ℝ)
    (hx : ∀ k t, HasDerivAt (X k) (X (k+1) t) t)
    (he : ∀ t, X 0 (-t) = X 0 t)
    (m : ℕ) (h : X 0 =O[𝓝 0] (fun t : ℝ => t^(2*m+1))) :
    X 0 =O[𝓝 0] (fun t : ℝ => t^(2*m+2)) := by
  have hz := p86_final_lower_jets X hx (2*m+1) h
  have ht := p86_final_real_taylor X hx (2*m+1) hz
  have ho := p86_F_odd_jet_zero X hx he m
  simpa [ho] using ht

-- Build the residual from the actual physical moment towers.
def p86_final_Rjet (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (k : ℕ) (t : ℝ) : ℝ :=
  b z^2 * p86_1_V N a b (p86_G_e0 z) k t -
    p85_3_realPairJet (fun l => p86_1_K N a b (p86_G_e0 z) (l+1))
      (fun l => p86_1_K N a b (p86_G_e0 z) (l+1)) k 0 0 t / 4

theorem p86_final_Rjet_step (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (p86_final_Rjet N a b z k) (p86_final_Rjet N a b z (k+1) t) t := by
  unfold p86_final_Rjet
  exact ((p86_1_V_step N a b (p86_G_e0 z) k t).const_mul (b z^2)).sub
    ((p85_3_realPairJet_hasDerivAt _ _
      (fun l s => p86_1_K_step N a b (p86_G_e0 z) (l+1) s)
      (fun l s => p86_1_K_step N a b (p86_G_e0 z) (l+1) s) k 0 0 t).div_const 4)

theorem p86_final_Rjet_zero (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) :
    p86_final_Rjet N a b z 0 t = p86_R_residual N a b z t := by
  have hK : p86_1_K N a b (p86_G_e0 z) 0 =
      (fun s => krylovComplexityAt N a b s (p86_G_e0 z)) := by
    funext s
    simp [p86_1_K, p85_2_momentJet, p85_2_probabilityJet_zero,
      krylovComplexityAt, krylovComplexity]
  have hd := (p86_1_K_step N a b (p86_G_e0 z) 0 t).deriv
  rw [hK] at hd
  simp only [p86_final_Rjet, p86_R_residual, p86_F_variance_zero_bridge,
    p85_3_realPairJet, hd, pow_two]

#print axioms p86_final_real_taylor
#print axioms p86_final_monomial_unique
#print axioms p86_final_lower_jets
#print axioms p86_final_even_upgrade
#print axioms p86_final_Rjet_step
#print axioms p86_final_Rjet_zero
end
end Lanzarini
