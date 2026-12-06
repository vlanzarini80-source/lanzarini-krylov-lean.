import P86_3j2_ComparisonWalkLocality

open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

private abbrev Z (N : ℕ) (b : Fin N → ℝ) (j : Fin N) := p86_3h_z N b j

theorem p86_3j3_pair_agreement (N : ℕ) (b d : Fin N → ℝ)
    (ell : ℕ) (j : Fin N)
    (h : ∀ a < ell, p86_3c_edge N b a = p86_3c_edge N d a)
    (k u v : ℕ) (hk : k+u+v < 2*ell+2) :
    p85_2_pairJet (Z N b j) (Z N b j) k u v 0 =
    p85_2_pairJet (Z N d j) (Z N d j) k u v 0 := by
  induction k generalizing u v with
  | zero =>
    by_cases hu : u < j.val
    · simp [p85_2_pairJet, p86_3h_z_zero N b j u hu, p86_3h_z_zero N d j u hu]
    · by_cases hv : v < j.val
      · simp [p85_2_pairJet, p86_3h_z_zero N b j v hv, p86_3h_z_zero N d j v hv]
      · have hj : j.val ≤ ell := by omega
        have eqz (a : ℕ) (ha : a+j.val < 2*ell+2) : Z N b j a 0 = Z N d j a 0 := by
          unfold Z p86_3h_z
          rw [p86_3g_state_tower, p86_3g_state_tower]
          exact p86_3j2_physical_jet_agreement N b d ell a j h hj ha
        simp only [p85_2_pairJet, eqz u (by omega), eqz v (by omega)]
  | succ k ih =>
    simp only [p85_2_pairJet]
    rw [ih (u+1) v (by omega), ih u (v+1) (by omega)]

theorem p86_3j3_centering_jet (N : ℕ) (b d : Fin N → ℝ)
    (ell k : ℕ)
    (h : ∀ a < ell, p86_3c_edge N b a = p86_3c_edge N d a)
    (hk : k < 2*ell+2) :
    iteratedDeriv k (p86_3h_K N b) 0 = iteratedDeriv k (p86_3h_K N d) 0 := by
  unfold p86_3h_K
  rw [p85_2_moment_iteratedDeriv, p85_2_moment_iteratedDeriv]
  unfold p85_2_momentJet
  apply Finset.sum_congr rfl
  intro j hj
  change (j.val : ℝ) * (p85_2_pairJet (Z N b j) (Z N b j) k 0 0 0).re =
    (j.val : ℝ) * (p85_2_pairJet (Z N d j) (Z N d j) k 0 0 0).re
  rw [p86_3j3_pair_agreement N b d ell j h k 0 0 (by omega)]

theorem p86_3j3_taylor_tower (X : ℕ → ℝ → ℂ)
    (hX : ∀ k t, HasDerivAt (X k) (X (k+1) t) t)
    (n : ℕ) (hz : ∀ k < n, X k 0 = 0) :
    X 0 =O[𝓝 0] (fun t : ℝ => t^n) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (X 0) := by
    apply (contDiff_iff_iteratedDeriv (n := (⊤ : ℕ∞))).mpr
    constructor
    · intro k hk
      have he : iteratedDeriv k (X 0) = X k := funext (p86_3b_complex_tower X hX k)
      rw [he]
      exact continuous_iff_continuousAt.mpr fun t => (hX k t).continuousAt
    · intro k hk
      have he : iteratedDeriv k (X 0) = X k := funext (p86_3b_complex_tower X hX k)
      rw [he]
      intro t
      exact (hX k t).differentiableAt
  have hall := (contDiff_iff_iteratedDeriv (n := (⊤ : ℕ∞))).mp hs
  have hf : ContDiff ℝ (n : WithTop ℕ∞) (X 0) := by
    apply (contDiff_iff_iteratedDeriv (n := (n : ℕ∞))).mpr
    exact ⟨fun k _ => hall.1 k le_top, fun k hk => hall.2 k (lt_of_lt_of_le hk le_top)⟩
  have ht := taylor_isLittleO (f := X 0) (n := n) (x₀ := 0)
    (s := Set.univ) convex_univ (Set.mem_univ 0) hf.contDiffOn
  simp only [nhdsWithin_univ, sub_zero] at ht
  have hp (t : ℝ) : taylorWithinEval (X 0) n Set.univ 0 t =
      ((n.factorial : ℝ)⁻¹ * t^n) • X n 0 := by
    rw [taylor_within_apply]
    simp only [iteratedDerivWithin_univ, sub_zero, Finset.sum_range_succ]
    have hsum : (∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹ * t^k) •
        iteratedDeriv k (X 0) 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [p86_3b_complex_tower X hX, hz k (Finset.mem_range.mp hk), smul_zero]
    rw [hsum, zero_add, p86_3b_complex_tower X hX]
  have hc : (fun t : ℝ => taylorWithinEval (X 0) n Set.univ 0 t) =O[𝓝 0] (fun t : ℝ => t^n) := by
    apply Asymptotics.IsBigO.of_bound (‖(n.factorial : ℝ)⁻¹‖ * ‖X n 0‖)
    filter_upwards [] with t
    rw [hp, norm_smul, norm_mul]
    simp only [norm_pow]
    ring_nf
  have he : (fun t : ℝ => X 0 t - taylorWithinEval (X 0) n Set.univ 0 t) +
      (fun t : ℝ => taylorWithinEval (X 0) n Set.univ 0 t) = X 0 := by
    funext t
    simp
  rw [← he]
  exact ht.isBigO.add hc

theorem p86_3j3_amplitude_velocity (N : ℕ) (b d : Fin N → ℝ)
    (ell : ℕ) (j : Fin N) (s : ℕ) (hj : j.val ≤ ell)
    (h : ∀ a < ell, p86_3c_edge N b a = p86_3c_edge N d a) :
    (fun t : ℝ => Z N b j s t - Z N d j s t) =O[𝓝 0]
      (fun t : ℝ => t^(2*ell+2-j.val-s)) := by
  apply p86_3j3_taylor_tower (fun k t => Z N b j (k+s) t - Z N d j (k+s) t)
  · intro k t
    simpa [Z, p86_3h_z, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (p85_2_z_hasDerivAt N (fun _ => 0) b (fun i => if i.val = 0 then 1 else 0) j (k+s) t).sub
      (p85_2_z_hasDerivAt N (fun _ => 0) d (fun i => if i.val = 0 then 1 else 0) j (k+s) t)
  · intro k hk
    unfold Z p86_3h_z
    rw [p86_3g_state_tower, p86_3g_state_tower,
      p86_3j2_physical_jet_agreement N b d ell (k+s) j h hj (by omega), sub_self]

#print axioms p86_3j3_pair_agreement
#print axioms p86_3j3_centering_jet
#print axioms p86_3j3_taylor_tower
#print axioms p86_3j3_amplitude_velocity
end
end Lanzarini
