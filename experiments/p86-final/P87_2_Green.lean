import P87_2_Carleman
open scoped BigOperators ENNReal
namespace Lanzarini
noncomputable section

def p872_flux (b : ℕ → ℝ) (u : ℕ → ℂ) (n : ℕ) : ℝ :=
  b (n+1) * ((u n).re * (u (n+1)).im - (u n).im * (u (n+1)).re)

theorem p872_green_step (a b c : ℝ) (x y w z : ℂ)
    (h : (a:ℂ)*y + (b:ℂ)*w + (c:ℂ)*x = z*y) :
    b*(y.re*w.im-y.im*w.re) -
      c*(x.re*y.im-x.im*y.re) = z.im*‖y‖^2 := by
  have hh := congrArg (fun v : ℂ => (v * (starRingEnd ℂ) y).im) h
  simp only [add_mul, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hh
  rw [Complex.sq_norm, Complex.normSq_apply]
  linear_combination hh

theorem p872_green_identity (a b : ℕ → ℝ) (u : ℕ → ℂ) (z : ℂ)
    (h : ∀ n, p871_step a b u n = z*u n) (n : ℕ) :
    p872_flux b u n = z.im * ∑ j ∈ Finset.range (n+1), ‖u j‖^2 := by
  induction n with
  | zero =>
    have h0 := h 0
    simp only [p871_step, if_pos rfl, add_zero] at h0
    have hh := p872_green_step (a 0) (b 1) 0 0 (u 0) (u 1) z (by simpa using h0)
    simpa [p872_flux] using hh
  | succ n ih =>
    have hs := h (n+1)
    simp only [p871_step, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hs
    have hh := p872_green_step (a (n+1)) (b (n+1+1)) (b (n+1))
      (u n) (u (n+1)) (u (n+1+1)) z hs
    rw [Finset.sum_range_succ, mul_add, ← ih]
    unfold p872_flux at *
    linarith

#print axioms p872_green_step
#print axioms p872_green_identity
end
end Lanzarini
