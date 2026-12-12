import P86_FinalTheorem81
open Filter Asymptotics
open scoped Topology Matrix.Norms.Operator
namespace Lanzarini
noncomputable section

theorem p86_physical_even_remainder (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = 0)
    (hN : r+2 < N) (h : ∀ l < r, p86_3i2_omega N b l = 0)
    (hb : 0 < p86_3c_edge N b 0) (z : Fin N) (hz : z.val = 0) :
    (fun t : ℝ => p86_R_residual N a b z t -
      p86_L_total N a b r z*t^(2*(r+4))) =O[𝓝 0] (fun t : ℝ => t^(2*(r+4)+2)) := by
  let A := p86_L_total N a b r z
  let P : ℝ → ℝ := fun t => A*t^(2*(r+4))
  have hs : ContDiff ℝ (⊤ : ℕ∞) P := by
    exact contDiff_const.mul (contDiff_id.pow _)
  let X : ℕ → ℝ → ℝ := fun k t => p86_final_Rjet N a b z k t - iteratedDeriv k P t
  have hx (k : ℕ) (t : ℝ) : HasDerivAt (X k) (X (k+1) t) t := by
    have hd := ((contDiff_iff_iteratedDeriv (n := (⊤ : ℕ∞))).mp hs).2 k (by simp) t
    have hp : HasDerivAt (iteratedDeriv k P) (iteratedDeriv (k+1) P t) t := by
      simpa only [iteratedDeriv_succ] using hd.hasDerivAt
    exact (p86_final_Rjet_step N a b z k t).sub hp
  have hzero : X 0 = (fun t : ℝ => p86_R_residual N a b z t - A*t^(2*(r+4))) := by
    funext t
    simp [X,P,p86_final_Rjet_zero]
  have he (t : ℝ) : X 0 (-t) = X 0 t := by
    rw [hzero]
    exact p86_M_residual_error_even N a b r z t
  have hbnd : X 0 =O[𝓝 0] (fun t : ℝ => t^(2*(r+4)+1)) := by
    rw [hzero]
    exact p86_L_residual_dominant N a b r ha hN h hb z hz
  have hh := p86_final_even_upgrade X hx he (r+4) hbnd
  rw [hzero] at hh
  exact hh

theorem p86_physical_normalized (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = 0)
    (hN : r+2 < N) (h : ∀ l < r, p86_3i2_omega N b l = 0)
    (hb : 0 < p86_3c_edge N b 0) (z : Fin N) (hz : z.val = 0) :
    (fun t : ℝ => p86_R_residual N a b z t /
      (b z^2*krylovVarianceAt N a b t (p86_G_e0 z)) -
      (Complex.normSq (p86_N_off N b r) + Complex.normSq (p86_N_diag N a b r z)) /
        b z^4*t^(2*r+6)) =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8)) := by
  have hz' : z = ⟨0, by omega⟩ := Fin.ext hz
  have hb' : b z ≠ 0 := by
    have he : p86_3c_edge N b 0 = b z := by
      simp [p86_3c_edge, show 0+1 < N by omega, hz']
    rw [he] at hb
    exact hb.ne'
  have hr := p86_physical_even_remainder N a b r ha hN h hb z hz
  have hv := p86_J_variance_expansion N a b z hz (by omega)
  have hr' : (fun t : ℝ => p86_R_residual N a b z t -
      p86_L_total N a b r z*t^((2*r+6)+2)) =O[𝓝 0]
        (fun t : ℝ => t^((2*r+6)+4)) := by
    simpa only [show (2*r+6)+2 = 2*(r+4) by omega,
      show (2*r+6)+4 = 2*(r+4)+2 by omega] using hr
  have hh := p86_M_normalize (p86_R_residual N a b z)
    (fun t => krylovVarianceAt N a b t (p86_G_e0 z)) (b z)
    (p86_L_total N a b r z) (2*r+6) hb' hr' hv
  rw [p86_N_total_two N a b r hN z] at hh
  simpa only [show (2*r+6)+2 = 2*r+8 by omega] using hh

theorem p86_physical_matrix_shift (N : ℕ) (a b : Fin N → ℝ) (c : ℝ) :
    jacobiComplex N (fun j => a j + c) b =
      jacobiComplex N a b + (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [jacobiComplex,jacobiReal,jacobiRealEntry,Matrix.one_apply]
  · simp [jacobiComplex,jacobiReal,jacobiRealEntry,Matrix.one_apply,hij]

#print axioms p86_physical_even_remainder
#print axioms p86_physical_normalized
#print axioms p86_physical_matrix_shift
end
end Lanzarini
