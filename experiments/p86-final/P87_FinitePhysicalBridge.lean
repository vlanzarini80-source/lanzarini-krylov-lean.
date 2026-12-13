import P86_91_OriginalClosure
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

theorem p87_variance_positive (V : ℝ → ℝ) (b : ℝ) (hb : b ≠ 0)
    (hv : (fun t : ℝ => V t-b^2*t^2) =O[𝓝 0] (fun t : ℝ => t^4)) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < V t := by
  obtain ⟨C,hC,hCv⟩ := hv.exists_pos
  have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
  let d : ℝ := min 1 (b^2/(2*C))
  have hd : 0 < d := lt_min zero_lt_one (div_pos hb2 (by positivity))
  have hs : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ < d := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := eventually_mem_nhdsWithin
  filter_upwards [hCv.bound.filter_mono nhdsWithin_le_nhds,
    hs.filter_mono nhdsWithin_le_nhds, hn] with t ht hsmall hne
  have hsmall' : |t| < d := by simpa only [Real.norm_eq_abs] using hsmall
  have h1 : |t| ≤ 1 := (le_of_lt hsmall').trans (min_le_left _ _)
  have h2 : |t| ≤ b^2/(2*C) := (le_of_lt hsmall').trans (min_le_right _ _)
  have h3 : C* |t| ≤ b^2/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*C by positivity)).mp h2
    linarith
  have ht2 : |t|^2 = t^2 := sq_abs t
  simp only [Real.norm_eq_abs, abs_pow] at ht
  have hsmall4 : C* |t|^4 ≤ b^2/2*t^2 := by
    have hh : C* |t|^2 ≤ b^2/2 := by
      calc
        C* |t|^2 = (C* |t|)* |t| := by ring
        _ ≤ C* |t| := mul_le_of_le_one_right (by positivity) h1
        _ ≤ _ := h3
    calc
      C* |t|^4 = (C* |t|^2)* |t|^2 := by ring
      _ ≤ (b^2/2)* |t|^2 := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by rw [ht2]
  have hV : b^2/2*t^2 ≤ V t := by
    have hh := (abs_le.mp (ht.trans hsmall4)).1
    linarith
  exact (mul_pos (by positivity : 0 < b^2/2) (sq_pos_of_ne_zero hne)).trans_le hV

def p87_physical_D (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) : ℝ :=
  1-(deriv (fun s : ℝ => krylovComplexityAt N a b s (p86_G_e0 z)) t)^2 /
    (4*b z^2*krylovVarianceAt N a b t (p86_G_e0 z))

theorem p87_physical_bridge (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val = 0) (hN : 2 ≤ N) (hb : b z ≠ 0) :
    p87_physical_D N a b z =ᶠ[𝓝[≠] 0] p86_91_D N a b z := by
  have hv := p87_variance_positive _ (b z) hb (p86_J_variance_expansion N a b z hz hN)
  filter_upwards [hv] with t ht
  unfold p87_physical_D p86_91_D p86_R_residual
  field_simp [hb,ht.ne'] <;> ring

theorem p87_physical_rigidity (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (z : Fin N) (hz : z.val = 0) (hN : r+3 < N)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ r+3 → 0 < p86_paper_b N b j) :
    (p87_physical_D N a b z =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) ↔
      (∀ j : Fin N, j.val ≤ r+3 → a j = a z) ∧
      (∀ l ≤ r, p86_paper_omega N b l = 0) := by
  have hz0 : (⟨0,by omega⟩ : Fin N) = z := Fin.ext hz.symm
  have hb1 : b z ≠ 0 := by
    have h := hb 1 (by omega) (by omega)
    simpa [p86_paper_b,p86_3c_edge,show 1 < N by omega,hz0] using h.ne'
  have he := p87_physical_bridge N a b z hz (by omega) hb1
  constructor
  · intro h
    exact (p86_theorem91_original N a b r z hz hN hb).1 (h.congr' he Filter.EventuallyEq.rfl)
  · intro h
    exact ((p86_theorem91_original N a b r z hz hN hb).2 h).congr' he.symm Filter.EventuallyEq.rfl

#print axioms p87_variance_positive
#print axioms p87_physical_bridge
#print axioms p87_physical_rigidity
end
end Lanzarini
