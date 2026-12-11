import P86_12_AsymptoticAssembly
open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

theorem p86_L_power_weaken (p q : ℕ) (h : p ≤ q) :
    (fun t : ℝ => t^q) =O[𝓝 0] (fun t : ℝ => t^p) := by
  apply IsBigO.of_bound 1
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht
  have hs : ‖t‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using ht)
  rw [one_mul, norm_pow, norm_pow, show q = p+(q-p) by omega, pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hs)

def p86_L_coeff (N : ℕ) (a b : Fin N → ℝ) (r : ℕ) (z i j : Fin N) : ℂ :=
  if i.val = 1 ∧ j.val = r+2 then
    ((-Complex.I)^(r+3) * (-2 * (p86_3c_edge N b 0 : ℂ) *
      (p86_3c_B (p86_3c_edge N b) (r+2) : ℂ) *
      (p86_3i2_omega N b r : ℂ))) / ((r+4).factorial : ℂ)
  else if i.val = 1 ∧ j.val = r+3 then
    ((-Complex.I)^(r+5) * (b z : ℂ) * (a j : ℂ) *
      ∏ l : Fin j.val, (b ⟨l.val, by omega⟩ : ℂ)) / ((r+4).factorial : ℂ)
  else 0

def p86_L_total (N : ℕ) (a b : Fin N → ℝ) (r : ℕ) (z : Fin N) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    Complex.normSq (p86_L_coeff N a b r z i j)

theorem p86_L_coordinate (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = 0)
    (hN : r+2 < N) (h : ∀ l < r, p86_3i2_omega N b l = 0)
    (hb : 0 < p86_3c_edge N b 0) (z i j : Fin N) (hz : z.val = 0)
    (hij : i.val < j.val) :
    (fun t : ℝ => Complex.normSq (p86_3b_wedge N a b (p86_G_e0 z) i j 0 t) -
      Complex.normSq (p86_L_coeff N a b r z i j)*t^(2*(r+4)))
        =O[𝓝 0] (fun t : ℝ => t^(2*(r+4)+1)) := by
  by_cases hc : i.val = 1 ∧ j.val = r+2
  · have hh := p86_T_offdiag_expansion N a b r ha z i j hz hc.1 hc.2 h
    simpa only [p86_L_coeff, if_pos hc, Nat.add_assoc] using
      p86_J_square_expansion _ _ (r+4) hh
  · by_cases hd : i.val = 1 ∧ j.val = r+3
    · have hh := p86_T_diag_expansion N a b (r+3) (by omega) ha z i j hz hd.1 hd.2
      simpa only [p86_L_coeff, if_neg hc, if_pos hd, Nat.add_assoc] using
        p86_J_square_expansion _ _ (r+4) hh
    · have hh := p86_R_noncritical_square N a b r ha hN h hb z i j hz hij hc hd
      have hw := hh.trans (p86_L_power_weaken (2*(r+4)+1) (2*r+10) (by omega))
      simpa [p86_L_coeff, hc, hd] using hw

theorem p86_L_residual_dominant (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = 0)
    (hN : r+2 < N) (h : ∀ l < r, p86_3i2_omega N b l = 0)
    (hb : 0 < p86_3c_edge N b 0) (z : Fin N) (hz : z.val = 0) :
    (fun t : ℝ => p86_R_residual N a b z t - p86_L_total N a b r z*t^(2*(r+4)))
      =O[𝓝 0] (fun t : ℝ => t^(2*(r+4)+1)) := by
  have hs := p86_J_sum_expansion (Finset.univ : Finset (Fin N))
    (fun i t => ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      Complex.normSq (p86_3b_wedge N a b (p86_G_e0 z) i j 0 t))
    (fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      Complex.normSq (p86_L_coeff N a b r z i j))
    (2*(r+4)) (by
      intro i _
      apply p86_J_sum_expansion
      intro j hj
      exact p86_L_coordinate N a b r ha hN h hb z i j hz
        (Finset.mem_filter.mp hj).2)
  have hq := (p86_R_scalar_square N a b (r+3) (by omega) ha z hz).trans
    (p86_L_power_weaken (2*(r+4)+1) (4*(r+3)) (by omega))
  have he : (fun t : ℝ => p86_R_residual N a b z t -
      p86_L_total N a b r z*t^(2*(r+4))) =
      (fun t : ℝ => (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        Complex.normSq (p86_3b_wedge N a b (p86_G_e0 z) i j 0 t)) -
        p86_L_total N a b r z*t^(2*(r+4))) +
      (fun t : ℝ => (p86_S_inner N a b z 0 t).im^2) := by
    funext t
    rw [p86_R_exact_assembly N a b z hz (by omega) (ha z (by omega))]
    simp only [Pi.add_apply]
    ring
  rw [he]
  exact hs.add hq

theorem p86_L_terminal_diagonal_absent (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (z i j : Fin N) (hN : N ≤ r+3) (hc : ¬ (i.val = 1 ∧ j.val = r+2)) :
    p86_L_coeff N a b r z i j = 0 := by
  have hd : ¬ (i.val = 1 ∧ j.val = r+3) := by
    intro h
    have := j.isLt
    omega
  simp [p86_L_coeff, hc, hd]

#print axioms p86_L_power_weaken
#print axioms p86_L_coordinate
#print axioms p86_L_residual_dominant
#print axioms p86_L_terminal_diagonal_absent
end
end Lanzarini
