import P87_8za_ZeroTailBoundary
open scoped ENNReal
namespace Lanzarini
noncomputable section

theorem p878zb_contract (N : ℕ) (x : p871_L2) : ‖p878u_tailProj N x‖ ≤ ‖x‖ := by
  have hs := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have he := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hs he
  have h := hs.sum_add_tsum_nat_add N
  simp only [add_comm _ N] at h
  have hp : 0 ≤ ∑ i ∈ Finset.range N, ‖x i‖^2 := by positivity
  have hb : ‖p878u_tailProj N x‖^2 ≤ ‖x‖^2 := by
    rw [p878u_tailProj_norm_sq,he]
    exact h ▸ le_add_of_nonneg_left hp
  nlinarith [norm_nonneg x]

theorem p878zb_tail_all (s : ℕ) (q R : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (x : p871_L2) (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (B : ℝ) (h : ∀ t : ℝ, |t| ≤ R → ∀ N : ℕ, s ≤ N →
      ‖p878u_tailProj N (U t x)‖ ≤ B*(max (N:ℝ) 1)^(s+1)*q^(N-s)) :
    ∀ t : ℝ, |t| ≤ R → ∀ N : ℕ,
      ‖p878u_tailProj N (U t x)‖ ≤ max B ‖x‖*(max (N:ℝ) 1)^(s+1)*q^((N:ℤ)-s) := by
  intro t ht N
  have hm := le_max_right (N:ℝ) 1
  have hp := one_le_pow₀ hm (n:=s+1)
  by_cases hn : s ≤ N
  · rw [← Int.ofNat_sub hn,zpow_natCast]
    exact (h t ht N hn).trans (by gcongr; exact le_max_left B ‖x‖)
  · have he : (N:ℤ)-s = -((s-N:ℕ):ℤ) := by omega
    rw [he,zpow_neg,zpow_natCast]
    have hi : 1 ≤ (q^(s-N))⁻¹ := (one_le_inv₀ (by positivity)).mpr
      (pow_le_one₀ hq.le hq1)
    apply (p878zb_contract N _).trans
    rw [(U t).norm_map]
    exact (le_max_right B ‖x‖).trans
      ((le_mul_of_one_le_right (le_trans (norm_nonneg x) (le_max_right B ‖x‖)) hp).trans
       (le_mul_of_one_le_right (by positivity) hi))
theorem p878zb_physical_tail_all (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
    ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
      (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x = U t (U r x)) ∧
      (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
        ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
          y=(-Complex.I) • (p871_minimal a b).closure v) ∧
      (∀ s : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ R → ∀ N : ℕ, 
        ‖p878u_tailProj N (U t (p871_powerL2 a b s))‖ ≤
          B*(max (N:ℝ) 1)^(s+1)*(3*C*R)^((N:ℤ)-s)) := by
  obtain ⟨U,h0,hadd,hgen,htail⟩ := p878za_tail_boundary_complete a b C R hC hR hCR ha hb hp
  refine ⟨U,h0,hadd,hgen,?_⟩
  intro s
  obtain ⟨B,hB,h⟩ := htail s
  exact ⟨max B ‖p871_powerL2 a b s‖,hB.trans (le_max_left _ _),
    p878zb_tail_all s (3*C*R) R (by positivity) hCR.le (p871_powerL2 a b s) U B h⟩

#print axioms p878zb_contract
#print axioms p878zb_tail_all
#print axioms p878zb_physical_tail_all
end
end Lanzarini
