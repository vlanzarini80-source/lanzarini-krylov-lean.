import P86_3g_PhysicalLeibnizSupport

namespace Lanzarini

noncomputable def p86_3h_K (N : ℕ) (b : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin N, (j.val : ℝ) * Complex.normSq
    (jacobiState N (fun _ => 0) b t (fun i => if i.val = 0 then 1 else 0) j)

noncomputable def p86_3h_z (N : ℕ) (b : Fin N → ℝ) (j : Fin N) :=
  p85_2_z N (fun _ => 0) b (fun i => if i.val = 0 then 1 else 0) j

theorem p86_3h_z_zero (N : ℕ) (b : Fin N → ℝ) (j : Fin N)
    (k : ℕ) (h : k < j.val) : p86_3h_z N b j k 0 = 0 :=
  p86_3g_state_zero N b j k h

theorem p86_3h_z_one (N : ℕ) (b : Fin N → ℝ) (j : Fin N)
    (h : j.val = 1) :
    p86_3h_z N b j 1 0 = -Complex.I * (p86_3c_edge N b 0 : ℂ) := by
  unfold p86_3h_z
  rw [p86_3g_state_tower, p86_3d_phase_bridge, h, p86_3c_walk_first]
  simp [p86_3c_B]

theorem p86_3h_K_zero (N : ℕ) (b : Fin N → ℝ) :
    iteratedDeriv 0 (p86_3h_K N b) 0 = 0 := by
  unfold p86_3h_K
  rw [p85_2_moment_iteratedDeriv]
  unfold p85_2_momentJet
  apply Finset.sum_eq_zero
  intro j hj
  change (j.val : ℝ) *
    (p85_2_pairJet (p86_3h_z N b j) (p86_3h_z N b j) 0 0 0 0).re = 0
  by_cases h : j.val = 0
  · simp [h]
  · simp [p85_2_pairJet, p86_3h_z_zero N b j 0 (by omega)]

theorem p86_3h_K_first (N : ℕ) (b : Fin N → ℝ) :
    iteratedDeriv 1 (p86_3h_K N b) 0 = 0 := by
  unfold p86_3h_K
  rw [p85_2_moment_iteratedDeriv]
  unfold p85_2_momentJet
  apply Finset.sum_eq_zero
  intro j hj
  change (j.val : ℝ) *
    (p85_2_pairJet (p86_3h_z N b j) (p86_3h_z N b j) 1 0 0 0).re = 0
  by_cases h : j.val = 0
  · simp [h]
  · simp [p85_2_pairJet, p86_3h_z_zero N b j 0 (by omega)]

theorem p86_3h_K_second (N : ℕ) (b : Fin N → ℝ) (hN : 2 ≤ N) :
    iteratedDeriv 2 (p86_3h_K N b) 0 = 2 * p86_3c_edge N b 0 ^ 2 := by
  unfold p86_3h_K
  rw [p85_2_moment_iteratedDeriv]
  unfold p85_2_momentJet
  let u : Fin N := ⟨1, by omega⟩
  rw [Finset.sum_eq_single u]
  · change (u.val : ℝ) *
      (p85_2_pairJet (p86_3h_z N b u) (p86_3h_z N b u) 2 0 0 0).re = _
    have hu : u.val = 1 := rfl
    have hz := p86_3h_z_zero N b u 0 (by omega)
    have ho := p86_3h_z_one N b u hu
    simp [p85_2_pairJet, hz, ho, hu, Complex.mul_re, Complex.mul_im,
      Complex.star_def] <;> ring
  · intro j hj hju
    change (j.val : ℝ) *
      (p85_2_pairJet (p86_3h_z N b j) (p86_3h_z N b j) 2 0 0 0).re = 0
    by_cases h : j.val = 0
    · simp [h]
    · have hne : j.val ≠ 1 := by
        intro he
        exact hju (Fin.ext he)
      have hz := p86_3h_z_zero N b j 0 (by omega)
      have ho := p86_3h_z_zero N b j 1 (by omega)
      simp [p85_2_pairJet, hz, ho]
  · simp

theorem p86_3h_K_second_edge (N : ℕ) (b : Fin N → ℝ) (hN : 2 ≤ N) :
    iteratedDeriv 2 (p86_3h_K N b) 0 = 2 * b ⟨0, by omega⟩ ^ 2 := by
  rw [p86_3h_K_second N b hN]
  simp [p86_3c_edge, show 0+1 < N by omega]

#print axioms p86_3h_z_zero
#print axioms p86_3h_z_one
#print axioms p86_3h_K_zero
#print axioms p86_3h_K_first
#print axioms p86_3h_K_second
#print axioms p86_3h_K_second_edge

end Lanzarini
