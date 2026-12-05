import P86_3j1_NoncriticalWedgeFoundations

namespace Lanzarini

theorem p86_3j2_walk_agreement (c d : ℕ → ℝ) (ell : ℕ)
    (h : ∀ a < ell, c a = d a) (k j : ℕ)
    (hj : j ≤ ell) (hk : k+j < 2*ell+2) :
    p86_3c_walk c k j = p86_3c_walk d k j := by
  induction k generalizing j with
  | zero => simp [p86_3c_walk]
  | succ k ih =>
    cases j with
    | zero =>
      by_cases he : ell = 0
      · have hk0 : k = 0 := by omega
        subst k
        simp [p86_3c_walk]
      · simp only [p86_3c_walk]
        rw [h 0 (by omega), ih 1 (by omega) (by omega)]
    | succ j =>
      simp only [p86_3c_walk]
      rw [h j (by omega), ih j (by omega) (by omega)]
      by_cases he : j+1 < ell
      · rw [h (j+1) he, ih (j+2) (by omega) (by omega)]
      · rw [p86_3c_walk_locality c k (j+2) (by omega),
          p86_3c_walk_locality d k (j+2) (by omega)]
        simp

theorem p86_3j2_physical_jet_agreement (N : ℕ) (b d : Fin N → ℝ)
    (ell k : ℕ) (j : Fin N)
    (h : ∀ a < ell, p86_3c_edge N b a = p86_3c_edge N d a)
    (hj : j.val ≤ ell) (hk : k+j.val < 2*ell+2) :
    p86_3d_jet N b k j = p86_3d_jet N d k j := by
  rw [p86_3d_phase_bridge, p86_3d_phase_bridge,
    p86_3j2_walk_agreement _ _ ell h k j.val hj hk]

theorem p86_3j2_velocity_jet_agreement (N : ℕ) (b d : Fin N → ℝ)
    (ell k : ℕ) (j : Fin N)
    (h : ∀ a < ell, p86_3c_edge N b a = p86_3c_edge N d a)
    (hj : j.val ≤ ell) (hk : k+j.val < 2*ell+1) :
    p86_3d_jet N b (k+1) j = p86_3d_jet N d (k+1) j :=
  p86_3j2_physical_jet_agreement N b d ell (k+1) j h hj (by omega)

#print axioms p86_3j2_walk_agreement
#print axioms p86_3j2_physical_jet_agreement
#print axioms p86_3j2_velocity_jet_agreement
end Lanzarini
