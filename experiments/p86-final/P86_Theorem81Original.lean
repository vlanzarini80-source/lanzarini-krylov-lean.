import P86_Theorem81Gauge
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

-- Paper indexing: the incoming edge at site j, with b_0 = 0.
def p86_paper_b (N : ℕ) (b : Fin N → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => p86_3c_edge N b j

def p86_paper_delta (N : ℕ) (a : Fin N → ℝ) (z : Fin N) (j : ℕ) : ℝ :=
  if h : j < N then a ⟨j,h⟩ - a z else 0

def p86_paper_omega (N : ℕ) (b : Fin N → ℝ) (r : ℕ) : ℝ :=
  p86_paper_b N b (r+3)^2 - 3*p86_paper_b N b (r+2)^2 +
    3*p86_paper_b N b (r+1)^2 - p86_paper_b N b r ^ 2

def p86_paper_C (N : ℕ) (a b : Fin N → ℝ) (r : ℕ) (z : Fin N) : ℝ :=
  (∏ j ∈ Finset.range (r+1), p86_paper_b N b (j+2)^2) /
    ((r+4).factorial : ℝ)^2 *
    (4*p86_paper_omega N b r ^ 2 +
      p86_paper_b N b (r+3)^2*p86_paper_delta N a z (r+3)^2)

theorem p86_original_omega (N : ℕ) (b : Fin N → ℝ) (r : ℕ) :
    p86_3i2_omega N b r = p86_paper_omega N b r := by
  unfold p86_3i2_omega p86_paper_omega
  rw [p86_3_third_difference]
  have hc (j : ℕ) : p86_3i2_c N b j = p86_paper_b N b j ^ 2 := by
    cases j <;> simp [p86_3i2_c,p86_paper_b]
  simp only [hc]

theorem p86_original_prod_split (f : ℕ → ℝ) (n : ℕ) :
    (∏ j ∈ Finset.range (n+1), f j)^2 =
      f 0 ^ 2 * ∏ j ∈ Finset.range n, f (j+1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (∏ j ∈ Finset.range (n+1+1), f j)^2 =
          ((∏ j ∈ Finset.range (n+1), f j)*f (n+1))^2 := by
            rw [Finset.prod_range_succ]
      _ = (∏ j ∈ Finset.range (n+1), f j)^2 * f (n+1)^2 := by
            exact mul_pow _ _ _
      _ = f 0^2 * (∏ j ∈ Finset.range n, f (j+1)^2) * f (n+1)^2 := by
            rw [ih]
      _ = f 0^2 * ∏ j ∈ Finset.range (n+1), f (j+1)^2 := by
            rw [Finset.prod_range_succ (fun j => f (j+1)^2) n]
            ring

theorem p86_original_coefficient (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (z : Fin N) (hz : z.val = 0) (hN : r+2 < N)
    (hb : 0 < p86_paper_b N b 1) :
    (Complex.normSq (p86_N_off N b r) +
      Complex.normSq (p86_N_diag N (fun j => a j-a z) b r z)) / b z^4 =
      p86_paper_C N a b r z := by
  classical
  have he : p86_3c_edge N b 0 = b z := by
    have hz' : z = ⟨0, by omega⟩ := Fin.ext hz
    simp [p86_3c_edge, show 0+1 < N by omega, hz']
  have hb' : b z ≠ 0 := by
    change 0 < p86_3c_edge N b 0 at hb
    rw [he] at hb
    exact hb.ne'
  let P : ℝ := ∏ j ∈ Finset.range (r+1), p86_paper_b N b (j+2)^2
  have hB : p86_3c_B (p86_3c_edge N b) (r+2)^2 = b z^2*P := by
    unfold p86_3c_B
    rw [p86_original_prod_split (p86_3c_edge N b) (r+1), he]
    rfl
  rw [p86_N_off_real, p86_N_diag_real, hB, he, p86_original_omega]
  unfold p86_paper_C
  change _ = P / ((r+4).factorial : ℝ)^2 * _
  by_cases hd : r+3 < N
  · rw [dif_pos hd]
    have hprod :
        (∏ l : Fin (r+3), b ⟨l.val, by omega⟩) =
          p86_3c_B (p86_3c_edge N b) (r+3) := by
      unfold p86_3c_B
      calc
        _ = ∏ l : Fin (r+3), p86_3c_edge N b l.val := by
          apply Finset.prod_congr rfl
          intro l hl
          simp [p86_3c_edge, show l.val+1 < N by omega]
        _ = _ := Fin.prod_univ_eq_prod_range _ _
    rw [hprod]
    have hB' : p86_3c_B (p86_3c_edge N b) (r+3)^2 =
        b z^2*P*p86_paper_b N b (r+3)^2 := by
      unfold p86_3c_B at hB ⊢
      rw [Finset.prod_range_succ, mul_pow, hB]
      rfl
    rw [hB']
    simp only [p86_paper_delta, dif_pos hd]
    field_simp [hb'] <;> ring
  · rw [dif_neg hd]
    have ht : p86_paper_b N b (r+3) = 0 := by
      exact p86_3c_terminal N b (r+2) (by omega)
    rw [ht]
    field_simp [hb'] <;> ring

-- Equation (17), with the original hypotheses and the actual physical evolution.
theorem p86_theorem81_original (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (z : Fin N) (hz : z.val = 0) (hN : r+2 < N)
    (ha : ∀ j : Fin N, j.val < r+3 → a j = a z)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ r+2 → 0 < p86_paper_b N b j)
    (hω : ∀ l < r, p86_paper_omega N b l = 0) :
    (fun t : ℝ => p86_R_residual N a b z t /
      (b z^2*krylovVarianceAt N a b t (p86_G_e0 z)) -
      p86_paper_C N a b r z*t^(2*r+6))
        =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8)) := by
  have hb1 := hb 1 (by omega) (by omega)
  have hw : ∀ l < r, p86_3i2_omega N b l = 0 := by
    intro l hl
    rw [p86_original_omega]
    exact hω l hl
  have hh := p86_theorem81_general N a b r z hz ha hN hw hb1
  rw [p86_original_coefficient N a b r z hz hN hb1] at hh
  exact hh

-- Remark 8.2: a zero incoming terminal edge removes the diagonal defect.
theorem p86_theorem81_terminal (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (z : Fin N) (ht : p86_paper_b N b (r+3) = 0) :
    p86_paper_C N a b r z =
      (∏ j ∈ Finset.range (r+1), p86_paper_b N b (j+2)^2) /
        ((r+4).factorial : ℝ)^2 * (4*p86_paper_omega N b r ^ 2) := by
  unfold p86_paper_C
  rw [ht]
  ring

#print axioms p86_original_omega
#print axioms p86_original_prod_split
#print axioms p86_original_coefficient
#print axioms p86_theorem81_original
#print axioms p86_theorem81_terminal
end
end Lanzarini
