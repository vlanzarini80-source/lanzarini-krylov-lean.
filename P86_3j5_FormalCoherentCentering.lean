import P86_3j4_QuadraticCoherentComparison

namespace Lanzarini
noncomputable section

def p86_3j5_weight (A B : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (A*(n:ℝ)+A+B)*p86_3j5_weight A B n / ((n:ℝ)+1)

def p86_3j5_mass (A B u : ℝ) (L : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (L+1), p86_3j5_weight A B n * u^n

def p86_3j5_moment (A B u : ℝ) (L : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (L+1), (n:ℝ)*p86_3j5_weight A B n * u^n

theorem p86_3j5_weight_step (A B : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*p86_3j5_weight A B (n+1) =
      (A*(n:ℝ)+A+B)*p86_3j5_weight A B n := by
  rw [p86_3j5_weight]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem p86_3j5_moment_boundary (A B u : ℝ) (L : ℕ) :
    (1-A*u)*p86_3j5_moment A B u L -
      (A+B)*u*p86_3j5_mass A B u L =
      -((L:ℝ)+1)*p86_3j5_weight A B (L+1)*u^(L+1) := by
  induction L with
  | zero =>
    simp [p86_3j5_mass, p86_3j5_moment, p86_3j5_weight]
    <;> ring
  | succ L ih =>
    have hm : p86_3j5_moment A B u (L+1) =
        p86_3j5_moment A B u L +
          ((L:ℝ)+1)*p86_3j5_weight A B (L+1)*u^(L+1) := by
      unfold p86_3j5_moment
      rw [Finset.sum_range_succ]
      push_cast <;> rfl
    have hmass : p86_3j5_mass A B u (L+1) =
        p86_3j5_mass A B u L + p86_3j5_weight A B (L+1)*u^(L+1) := by
      unfold p86_3j5_mass
      rw [Finset.sum_range_succ]
    change (1-A*u)*p86_3j5_moment A B u (L+1) -
      (A+B)*u*p86_3j5_mass A B u (L+1) =
      -(((L+1:ℕ):ℝ)+1)*p86_3j5_weight A B (L+1+1)*u^(L+1+1)
    rw [hm, hmass]
    have hs := p86_3j5_weight_step A B (L+1)
    push_cast at hs ⊢
    rw [pow_succ u (L+1)]
    linear_combination ih + u^(L+1)*u*hs

theorem p86_3j5_normalized_center (A B u H : ℝ) (L : ℕ)
    (hn : H*p86_3j5_mass A B u L = 1) :
    (1-A*u)*(H*p86_3j5_moment A B u L) - (A+B)*u =
      -H*((L:ℝ)+1)*p86_3j5_weight A B (L+1)*u^(L+1) := by
  linear_combination H*p86_3j5_moment_boundary A B u L + (A+B)*u*hn

theorem p86_3j5_terminal_weight (A B : ℝ) (L : ℕ)
    (h : A*(L:ℝ)+A+B = 0) :
    p86_3j5_weight A B (L+1) = 0 := by
  rw [p86_3j5_weight, h, zero_mul, zero_div]

theorem p86_3j5_terminal_wedge (A B z H x y : ℝ) (L i j : ℕ)
    (hn : H*p86_3j5_mass A B (z^2) L = 1)
    (ht : A*(L:ℝ)+A+B = 0) :
    let K := H*p86_3j5_moment A B (z^2) L
    ((i:ℝ)-K)*x*(y*((j:ℝ)-(A*((j:ℝ)+1)+B)*z^2)) -
    ((j:ℝ)-K)*y*(x*((i:ℝ)-(A*((i:ℝ)+1)+B)*z^2)) = 0 := by
  dsimp
  apply p86_3j4_coherent_wedge
  have hb := p86_3j5_normalized_center A B (z^2) H L hn
  rw [p86_3j5_terminal_weight A B L ht] at hb
  simp only [mul_zero, zero_mul] at hb
  exact sub_eq_zero.mp hb

#print axioms p86_3j5_weight_step
#print axioms p86_3j5_moment_boundary
#print axioms p86_3j5_normalized_center
#print axioms p86_3j5_terminal_weight
#print axioms p86_3j5_terminal_wedge
end
end Lanzarini
