import P86_3d_PhysicalPhaseBridge

namespace Lanzarini

-- Coefficient after removing the common monomial t^ell.
def p86_3e_reduced (n A a B d C t : ℝ) : ℝ :=
  (1-C*t^2)*(A+a*t^2)*(n*B+(n+2)*d*t^2) -
  (n-C*t^2)*(B+d*t^2)*(A+3*a*t^2)

theorem p86_3e_centered_expansion (n A a B d C t : ℝ) :
    p86_3e_reduced n A a B d C t =
      (2*A*d-2*n*a*B+(1-n)*C*A*B)*t^2 +
      ((2-2*n)*a*d+C*((1-n)*a*B+(-n-1)*A*d+2*a*B))*t^4 +
      C*(1-n)*a*d*t^6 := by
  unfold p86_3e_reduced
  ring

def p86_3e_q (A B : ℝ) (j : ℕ) : ℝ :=
  A*(j : ℝ)^2+B*(j : ℝ)

theorem p86_3e_q_diff (A B : ℝ) (j : ℕ) :
    p86_3_diff (p86_3_diff (p86_3_diff (p86_3e_q A B))) j = 0 := by
  rw [p86_3_third_difference]
  simp only [p86_3e_q, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem p86_3e_q_sum (A B : ℝ) (n : ℕ) :
    6 * (∑ j ∈ Finset.range (n+1), p86_3e_q A B j) =
      A*(n : ℝ)*((n : ℝ)+1)*(2*(n : ℝ)+1) +
      3*B*(n : ℝ)*((n : ℝ)+1) := by
  induction n with
  | zero => simp [p86_3e_q]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    simp only [p86_3e_q] at *
    nlinarith [ih]

theorem p86_3e_prefix (c : ℕ → ℝ) (A B : ℝ) (r : ℕ)
    (h0 : c 0 = p86_3e_q A B 0)
    (h1 : c 1 = p86_3e_q A B 1)
    (h2 : c 2 = p86_3e_q A B 2)
    (h : ∀ j < r, p86_3_diff (p86_3_diff (p86_3_diff c)) j = 0) :
    c r = p86_3e_q A B r ∧ c (r+1) = p86_3e_q A B (r+1) ∧
      c (r+2) = p86_3e_q A B (r+2) := by
  induction r with
  | zero => exact ⟨h0,h1,h2⟩
  | succ r ih =>
    obtain ⟨ha,hb,hc⟩ := ih (fun j hj => h j (by omega))
    have hd := h r (by omega)
    have hq := p86_3e_q_diff A B r
    rw [p86_3_third_difference] at hd hq
    rw [ha,hb,hc] at hd
    exact ⟨hb,hc,by linarith⟩

theorem p86_3e_next_defect (c : ℕ → ℝ) (A B : ℝ) (r : ℕ)
    (h0 : c 0 = p86_3e_q A B 0)
    (h1 : c 1 = p86_3e_q A B 1)
    (h2 : c 2 = p86_3e_q A B 2)
    (h : ∀ j < r, p86_3_diff (p86_3_diff (p86_3_diff c)) j = 0) :
    c (r+3) - p86_3e_q A B (r+3) =
      p86_3_diff (p86_3_diff (p86_3_diff c)) r := by
  obtain ⟨ha,hb,hc⟩ := p86_3e_prefix c A B r h0 h1 h2 h
  have hq := p86_3e_q_diff A B r
  rw [p86_3_third_difference] at hq ⊢
  rw [ha,hb,hc]
  linarith

#print axioms p86_3e_centered_expansion
#print axioms p86_3e_q_diff
#print axioms p86_3e_q_sum
#print axioms p86_3e_prefix
#print axioms p86_3e_next_defect

end Lanzarini
