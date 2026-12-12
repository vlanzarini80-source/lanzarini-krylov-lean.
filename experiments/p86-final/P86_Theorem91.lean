import P86_Theorem81Original
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

def p86_91_D (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) : ℝ :=
  p86_R_residual N a b z t / (b z^2*krylovVarianceAt N a b t (p86_G_e0 z))

theorem p86_91_unique (c : ℝ) (n : ℕ)
    (h : (fun t : ℝ => c*t^n) =O[𝓝[≠] 0] (fun t : ℝ => t^(n+1))) : c = 0 := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  by_contra hn
  have hc : 0 < |c| := abs_pos.mpr hn
  have hh : ∀ᶠ t : ℝ in 𝓝[≠] 0, |c| ≤ C * |t| := by
    filter_upwards [hb.bound,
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

theorem p86_91_extract (D : ℝ → ℝ) (c : ℝ) (n m : ℕ) (hn : n+1 ≤ m)
    (h : D =O[𝓝[≠] 0] (fun t : ℝ => t^m))
    (he : (fun t : ℝ => D t-c*t^n) =O[𝓝[≠] 0] (fun t : ℝ => t^(n+2))) : c = 0 := by
  have h1 := h.trans ((p86_L_power_weaken (n+1) m hn).mono nhdsWithin_le_nhds)
  have h2 := he.trans ((p86_L_power_weaken (n+1) (n+2) (by omega)).mono nhdsWithin_le_nhds)
  apply p86_91_unique c n
  apply (h1.sub h2).congr_left
  intro t
  ring

theorem p86_91_coefficient_zero (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (z : Fin N)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ r+3 → 0 < p86_paper_b N b j) :
    p86_paper_C N a b r z = 0 ↔
      p86_paper_omega N b r = 0 ∧ p86_paper_delta N a z (r+3) = 0 := by
  have hp : 0 < ∏ j ∈ Finset.range (r+1), p86_paper_b N b (j+2)^2 := by
    apply Finset.prod_pos
    intro j hj
    have h := Finset.mem_range.mp hj
    exact sq_pos_of_ne_zero (hb (j+2) (by omega) (by omega)).ne'
  have hf : 0 < ((r+4).factorial : ℝ)^2 := by positivity
  have hb' : 0 < p86_paper_b N b (r+3)^2 :=
    sq_pos_of_ne_zero (hb (r+3) (by omega) (by omega)).ne'
  unfold p86_paper_C
  constructor
  · intro h
    have hsum := (mul_eq_zero.mp h).resolve_left (div_pos hp hf).ne'
    have h1 : 0 ≤ 4*p86_paper_omega N b r ^ 2 := by positivity
    have h2 : 0 ≤ p86_paper_b N b (r+3)^2*p86_paper_delta N a z (r+3)^2 := by positivity
    have h3 : p86_paper_omega N b r ^ 2 = 0 := by linarith
    have h4 : p86_paper_b N b (r+3)^2*p86_paper_delta N a z (r+3)^2 = 0 := by linarith
    exact ⟨pow_eq_zero h3, pow_eq_zero ((mul_eq_zero.mp h4).resolve_left hb'.ne')⟩
  · rintro ⟨h1,h2⟩
    rw [h1,h2]
    ring

-- Sufficiency is unconditional: Theorem 8.1 already supplies the remainder.
theorem p86_91_sufficient (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (z : Fin N) (hz : z.val = 0) (hN : r+3 < N)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ r+3 → 0 < p86_paper_b N b j)
    (ha : ∀ j : Fin N, j.val ≤ r+3 → a j = a z)
    (hw : ∀ l ≤ r, p86_paper_omega N b l = 0) :
    p86_91_D N a b z =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8)) := by
  have hc : p86_paper_C N a b r z = 0 :=
    (p86_91_coefficient_zero N a b r z hb).2
      ⟨hw r le_rfl, by simp [p86_paper_delta,hN,ha ⟨r+3,hN⟩ le_rfl]⟩
  have hh := p86_theorem81_original N a b r z hz (by omega)
    (fun j hj => ha j (by omega)) (fun j hj hk => hb j hj (by omega))
    (fun l hl => hw l (by omega))
  simpa only [hc, zero_mul, sub_zero,p86_91_D] using hh

-- Necessity at every depth, conditional only on the first two diagonal equalities.
-- No assertion of the low-order physical expansions is made here.
theorem p86_91_necessary_from_prefix (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (z : Fin N) (hz : z.val = 0) (hN : r+3 < N)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ r+3 → 0 < p86_paper_b N b j)
    (hbase : ∀ j : Fin N, j.val ≤ 2 → a j = a z)
    (hD : p86_91_D N a b z =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) :
    (∀ j : Fin N, j.val ≤ r+3 → a j = a z) ∧
      (∀ l ≤ r, p86_paper_omega N b l = 0) := by
  have step : ∀ s ≤ r+1,
      (∀ j : Fin N, j.val < s+3 → a j = a z) ∧
      (∀ l < s, p86_paper_omega N b l = 0) := by
    intro s
    induction s with
    | zero =>
      intro hs
      exact ⟨fun j hj => hbase j (by omega),fun l hl => by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨ha,hw⟩ := ih (by omega)
      have hsN : s+3 < N := by omega
      have hbS : ∀ j : ℕ, 1 ≤ j → j ≤ s+3 → 0 < p86_paper_b N b j :=
        fun j hj hk => hb j hj (by omega)
      have he := p86_theorem81_original N a b s z hz (by omega) ha
        (fun j hj hk => hbS j hj (by omega)) hw
      have hc := p86_91_extract (p86_91_D N a b z) (p86_paper_C N a b s z)
        (2*s+6) (2*r+8) (by omega) hD he
      obtain ⟨hω,hδ⟩ := (p86_91_coefficient_zero N a b s z hbS).1 hc
      have had : a ⟨s+3,hsN⟩ = a z := by
        simpa [p86_paper_delta,hsN,sub_eq_zero] using hδ
      constructor
      · intro j hj
        by_cases hj' : j.val < s+3
        · exact ha j hj'
        · have e : j = ⟨s+3,hsN⟩ := by
            apply Fin.ext
            change j.val = s+3
            omega
          rw [e,had]
      · intro l hl
        by_cases hl' : l < s
        · exact hw l hl'
        · have e : l = s := by omega
          rw [e,hω]
  obtain ⟨ha,hw⟩ := step (r+1) (by omega)
  exact ⟨fun j hj => ha j (by omega),fun l hl => hw l (by omega)⟩

-- Remark 9.2: an actual four-site witness with a zero terminal incoming edge.
theorem p86_91_terminal_counterexample :
    let a : Fin 4 → ℝ := ![0,0,0,1]
    let b : Fin 4 → ℝ := ![1,1,0,0]
    p86_paper_b 4 b 3 = 0 ∧ a 3 ≠ a 0 ∧
      p86_91_D 4 a b 0 =O[𝓝[≠] 0] (fun t : ℝ => t^8) := by
  dsimp only
  let a : Fin 4 → ℝ := ![0,0,0,1]
  let b : Fin 4 → ℝ := ![1,1,0,0]
  change p86_paper_b 4 b 3 = 0 ∧ a 3 ≠ a 0 ∧
    p86_91_D 4 a b 0 =O[𝓝[≠] 0] (fun t : ℝ => t^8)
  have ht : p86_paper_b 4 b 3 = 0 := by norm_num [p86_paper_b,p86_3c_edge,b]
  have hne : a 3 ≠ a 0 := by
    change (1 : ℝ) ≠ 0
    norm_num
  refine ⟨ht,hne,?_⟩
  have ha : ∀ j : Fin 4, j.val < 0+3 → a j = a 0 := by
    intro j hj
    have hj' : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hj' with h | h | h
    · exact congrArg a (show j = (0 : Fin 4) from Fin.ext h)
    · calc
        a j = a (1 : Fin 4) := congrArg a (Fin.ext h)
        _ = a 0 := rfl
    · calc
        a j = a (2 : Fin 4) := congrArg a (Fin.ext h)
        _ = a 0 := rfl
  have hb : ∀ j : ℕ, 1 ≤ j → j ≤ 0+2 → 0 < p86_paper_b 4 b j := by
    intro j hj hk
    have h : j = 1 ∨ j = 2 := by omega
    rcases h with rfl | rfl <;> norm_num [p86_paper_b,p86_3c_edge,b]
  have hw : ∀ l < (0:ℕ), p86_paper_omega 4 b l = 0 := by omega
  have hc : p86_paper_C 4 a b 0 0 = 0 := by
    norm_num [p86_paper_C,p86_paper_omega,p86_paper_b,p86_3c_edge,p86_paper_delta,a,b]
  have hh := p86_theorem81_original 4 a b 0 0 rfl (by decide) ha hb hw
  simpa [hc,p86_91_D] using hh

#print axioms p86_91_unique
#print axioms p86_91_extract
#print axioms p86_91_coefficient_zero
#print axioms p86_91_sufficient
#print axioms p86_91_necessary_from_prefix
#print axioms p86_91_terminal_counterexample
end
end Lanzarini
