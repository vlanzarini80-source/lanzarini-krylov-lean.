import P86_14_FinalNormalization
open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

-- Coefficients computed from the two actual critical amplitudes.
def p86_N_off (N : ℕ) (b : Fin N → ℝ) (r : ℕ) : ℂ :=
  ((-Complex.I)^(r+3) * (-2 * (p86_3c_edge N b 0 : ℂ) *
    (p86_3c_B (p86_3c_edge N b) (r+2) : ℂ) *
    (p86_3i2_omega N b r : ℂ))) / ((r+4).factorial : ℂ)

def p86_N_diag (N : ℕ) (a b : Fin N → ℝ) (r : ℕ) (z : Fin N) : ℂ :=
  if h : r+3 < N then
    ((-Complex.I)^(r+5) * (b z : ℂ) * (a ⟨r+3,h⟩ : ℂ) *
      ∏ l : Fin (r+3), (b ⟨l.val, by omega⟩ : ℂ)) / ((r+4).factorial : ℂ)
  else 0

theorem p86_N_total_two (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (hN : r+2 < N) (z : Fin N) :
    p86_L_total N a b r z =
      Complex.normSq (p86_N_off N b r) + Complex.normSq (p86_N_diag N a b r z) := by
  classical
  let i : Fin N := ⟨1, by omega⟩
  let j : Fin N := ⟨r+2, hN⟩
  unfold p86_L_total
  rw [Finset.sum_eq_single i]
  · have hi : i.val = 1 := rfl
    have hj : j.val = r+2 := rfl
    have hjmem : j ∈ Finset.univ.filter (fun k : Fin N => i < k) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val < j.val; omega⟩
    by_cases hd : r+3 < N
    · let k : Fin N := ⟨r+3, hd⟩
      have hk : k.val = r+3 := rfl
      have hkmem : k ∈ Finset.univ.filter (fun l : Fin N => i < l) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val < k.val; omega⟩
      have hjk : j ≠ k := by intro e; have := congrArg Fin.val e; omega
      rw [← Finset.sum_erase_add _ _ hjmem]
      have hkm : k ∈ (Finset.univ.filter (fun l : Fin N => i < l)).erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hjk,hkmem⟩
      rw [Finset.sum_eq_single k]
      · have ho : p86_L_coeff N a b r z i j = p86_N_off N b r := by
          simp [p86_L_coeff, p86_N_off, hi, hj]
        have hdiag : p86_L_coeff N a b r z i k = p86_N_diag N a b r z := by
          simp [p86_L_coeff, p86_N_diag, hi, hk, hd, k]
        rw [ho,hdiag]
        ring
      · intro l hl hlk
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have h1 : l.val ≠ r+2 := fun e => hlj (Fin.ext (e.trans hj.symm))
        have h2 : l.val ≠ r+3 := fun e => hlk (Fin.ext (e.trans hk.symm))
        simp [p86_L_coeff,h1,h2]
      · intro hh; exact (hh hkm).elim
    · rw [Finset.sum_eq_single j]
      · simp [p86_L_coeff,p86_N_off,p86_N_diag,hi,hj,hd]
      · intro l hl hlj
        have h1 : l.val ≠ r+2 := fun e => hlj (Fin.ext (e.trans hj.symm))
        have h2 : l.val ≠ r+3 := by have := l.isLt; omega
        simp [p86_L_coeff,h1,h2]
      · intro hh; exact (hh hjmem).elim
  · intro l hl hli
    have h1 : l.val ≠ 1 := fun e => hli (Fin.ext e)
    apply Finset.sum_eq_zero
    intro k hk
    simp [p86_L_coeff,h1]
  · simp

theorem p86_N_phase_norm (q : ℕ) (x : ℂ) :
    Complex.normSq ((-Complex.I)^q*x) = Complex.normSq x := by
  rw [Complex.normSq_mul, map_pow]
  simp [Complex.normSq, Complex.mul_re, Complex.mul_im]

theorem p86_N_off_real (N : ℕ) (b : Fin N → ℝ) (r : ℕ) :
    Complex.normSq (p86_N_off N b r) =
      (4 * (p86_3c_edge N b 0)^2 *
        (p86_3c_B (p86_3c_edge N b) (r+2))^2 *
        (p86_3i2_omega N b r)^2) / ((r+4).factorial : ℝ)^2 := by
  unfold p86_N_off
  rw [Complex.normSq_div, p86_N_phase_norm]
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_neg,
    Complex.normSq_natCast]
  norm_num [Complex.normSq, Complex.mul_re, Complex.mul_im]
  <;> ring

theorem p86_N_diag_real (N : ℕ) (a b : Fin N → ℝ) (r : ℕ) (z : Fin N) :
    Complex.normSq (p86_N_diag N a b r z) =
      if h : r+3 < N then
        b z^2 * (a ⟨r+3,h⟩)^2 *
          (∏ l : Fin (r+3), b ⟨l.val, by omega⟩)^2 / ((r+4).factorial : ℝ)^2
      else 0 := by
  classical
  by_cases h : r+3 < N
  · simp only [p86_N_diag, dif_pos h]
    rw [Complex.normSq_div]
    simp only [Complex.normSq_mul, map_pow, Complex.normSq_neg, Complex.normSq_I,
      one_pow, one_mul, Complex.normSq_ofReal, Complex.normSq_natCast]
    rw [map_prod]
    simp only [Complex.normSq_ofReal]
    rw [← Finset.prod_pow]
    simp only [pow_two]
  · simp [p86_N_diag,h]

theorem p86_N_explicit_residual (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = 0)
    (hN : r+2 < N) (h : ∀ l < r, p86_3i2_omega N b l = 0)
    (hb : 0 < p86_3c_edge N b 0) (z : Fin N) (hz : z.val = 0) :
    (fun t : ℝ => p86_R_residual N a b z t -
      (Complex.normSq (p86_N_off N b r) + Complex.normSq (p86_N_diag N a b r z))*t^(2*(r+4)))
        =O[𝓝 0] (fun t : ℝ => t^(2*(r+4)+1)) := by
  rw [← p86_N_total_two N a b r hN z]
  exact p86_L_residual_dominant N a b r ha hN h hb z hz

#print axioms p86_N_total_two
#print axioms p86_N_phase_norm
#print axioms p86_N_off_real
#print axioms p86_N_diag_real
#print axioms p86_N_explicit_residual
end
end Lanzarini
