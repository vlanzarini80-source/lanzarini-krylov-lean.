import P86_3j5_FormalCoherentCentering

namespace Lanzarini
noncomputable section

def p86_3j6_centerCoeff (A B : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => A*p86_3j6_centerCoeff A B n + (if n = 0 then A+B else 0)

theorem p86_3j6_center_unique (A B : ℝ) (K : ℕ → ℝ)
    (h0 : K 0 = 0)
    (hs : ∀ n, K (n+1) = A*K n + (if n = 0 then A+B else 0)) :
    ∀ n, K n = p86_3j6_centerCoeff A B n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, p86_3j6_centerCoeff, ih]

theorem p86_3j6_center_closed (A B : ℝ) (n : ℕ) :
    p86_3j6_centerCoeff A B (n+1) = (A+B)*A^n := by
  induction n with
  | zero => simp [p86_3j6_centerCoeff]
  | succ n ih =>
    rw [p86_3j6_centerCoeff, ih]
    simp only [Nat.succ_ne_zero, if_false, add_zero, pow_succ]
    ring

theorem p86_3j6_weight_unique (A B : ℝ) (w : ℕ → ℝ)
    (h0 : w 0 = 1)
    (hs : ∀ n : ℕ, ((n:ℝ)+1)*w (n+1) =
      (A*(n:ℝ)+A+B)*w n) :
    ∀ n, w n = p86_3j5_weight A B n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h := hs n
    rw [ih] at h
    have hw := p86_3j5_weight_step A B n
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    exact h.trans hw.symm

theorem p86_3j6_mass_origin (A B : ℝ) (L : ℕ) :
    p86_3j5_mass A B 0 L = 1 := by
  induction L with
  | zero => simp [p86_3j5_mass, p86_3j5_weight]
  | succ L ih =>
    unfold p86_3j5_mass at *
    rw [Finset.sum_range_succ, ih]
    simp

theorem p86_3j6_normalization_exists (A B u : ℝ) (L : ℕ)
    (hs : p86_3j5_mass A B u L ≠ 0) :
    ∃! H : ℝ, H*p86_3j5_mass A B u L = 1 := by
  refine ⟨(p86_3j5_mass A B u L)⁻¹, ?_, ?_⟩
  · exact inv_mul_cancel₀ hs
  · intro H h
    apply mul_right_cancel₀ hs
    exact h.trans (inv_mul_cancel₀ hs).symm

theorem p86_3j6_normalized_boundary (A B u : ℝ) (L : ℕ)
    (hs : p86_3j5_mass A B u L ≠ 0) :
    (1-A*u)*((p86_3j5_mass A B u L)⁻¹*p86_3j5_moment A B u L)
      - (A+B)*u =
      -(p86_3j5_mass A B u L)⁻¹*((L:ℝ)+1)*
        p86_3j5_weight A B (L+1)*u^(L+1) :=
  p86_3j5_normalized_center A B u _ L (inv_mul_cancel₀ hs)

#print axioms p86_3j6_center_unique
#print axioms p86_3j6_center_closed
#print axioms p86_3j6_weight_unique
#print axioms p86_3j6_mass_origin
#print axioms p86_3j6_normalization_exists
#print axioms p86_3j6_normalized_boundary
end
end Lanzarini
