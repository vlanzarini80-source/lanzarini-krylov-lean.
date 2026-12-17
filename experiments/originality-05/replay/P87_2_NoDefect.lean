import P87_2_Green
open scoped BigOperators ENNReal
namespace Lanzarini
noncomputable section

theorem p872_zero_initial (a b : ℕ → ℝ) (u : ℕ → ℂ) (z : ℂ)
    (hb : ∀ n, 0 < b (n+1))
    (h : ∀ n, p871_step a b u n = z*u n) (h0 : u 0 = 0) :
    ∀ n, u n = 0 := by
  have hp : ∀ n, u n = 0 ∧ u (n+1) = 0 := by
    intro n
    induction n with
    | zero =>
      have hh := h 0
      simp [p871_step, h0] at hh
      exact ⟨h0, hh.resolve_left (ne_of_gt (hb 0))⟩
    | succ n ih =>
      have hh := h (n+1)
      simp [p871_step, ih.1, ih.2, Nat.succ_ne_zero] at hh
      exact ⟨ih.2, hh.resolve_left (ne_of_gt (hb (n+1)))⟩
  exact fun n => (hp n).1

theorem p872_flux_bound (b : ℕ → ℝ) (u : ℕ → ℂ) (n : ℕ)
    (hb : 0 ≤ b (n+1)) :
    2 * |p872_flux b u n| ≤ b (n+1)*(‖u n‖^2 + ‖u (n+1)‖^2) := by
  have he : p872_flux b u n = b (n+1)*((starRingEnd ℂ) (u n) * u (n+1)).im := by
    simp only [p872_flux, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [he, abs_mul, abs_of_nonneg hb]
  have h1 := Complex.abs_im_le_norm ((starRingEnd ℂ) (u n) * u (n+1))
  rw [norm_mul, Complex.norm_conj] at h1
  have h2 : 2*‖u n‖*‖u (n+1)‖ ≤ ‖u n‖^2 + ‖u (n+1)‖^2 := by
    nlinarith [sq_nonneg (‖u n‖-‖u (n+1)‖)]
  calc
    _ ≤ b (n+1)*(2*‖u n‖*‖u (n+1)‖) := by
      have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*b (n+1) by positivity)
      linarith only [hh]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hb

theorem p872_carleman_no_defect (a b : ℕ → ℝ) (u : ℕ → ℂ) (z : ℂ)
    (hz : z.im ≠ 0) (hb : ∀ n, 0 < b (n+1))
    (hdiv : ¬ Summable (fun n => 1 / b (n+1)))
    (hs : Summable (fun n => ‖u n‖^2))
    (h : ∀ n, p871_step a b u n = z*u n) :
    ∀ n, u n = 0 := by
  by_cases h0 : u 0 = 0
  · exact p872_zero_initial a b u z hb h h0
  · exfalso
    apply p872_carleman_boundary_contradiction b (fun n => ‖u n‖^2)
      (2*|z.im| *‖u 0‖^2) (by positivity) hb hdiv hs
    intro n
    have hsum : ‖u 0‖^2 ≤ ∑ j ∈ Finset.range (n+1), ‖u j‖^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (by simp)
    have hnon : 0 ≤ ∑ j ∈ Finset.range (n+1), ‖u j‖^2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg ‖u j‖)
    have hflux := p872_flux_bound b u n (hb n).le
    rw [p872_green_identity a b u z h n, abs_mul, abs_of_nonneg hnon] at hflux
    exact (by
      calc
        _ ≤ 2*(|z.im| *(∑ j ∈ Finset.range (n+1), ‖u j‖^2)) := by
          have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*|z.im| by positivity)
          linarith only [hh]
        _ ≤ _ := hflux)

theorem p872_lp_no_defect (a b : ℕ → ℝ) (u : p871_L2) (z : ℂ)
    (hz : z.im ≠ 0) (hb : ∀ n, 0 < b (n+1))
    (hdiv : ¬ Summable (fun n => 1 / b (n+1)))
    (h : ∀ n, p871_step a b (fun j => u j) n = z*u n) :
    u = 0 := by
  have hs := (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have ht : Summable (fun n => ‖u n‖^2) := by
    simpa using hs
  apply lp.ext
  funext n
  exact p872_carleman_no_defect a b (fun j => u j) z hz hb hdiv ht h n

#print axioms p872_zero_initial
#print axioms p872_flux_bound
#print axioms p872_carleman_no_defect
#print axioms p872_lp_no_defect
end
end Lanzarini
