import P86_3j8_FormalNormalization

namespace Lanzarini
noncomputable section

-- Convolution of two weight sequences obeying the same quadratic slope.
theorem p86_3j9_convolution_step (A B D : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * (∑ i ∈ Finset.range (n+2),
      p86_3j5_weight A B (n+1-i)*p86_3j5_weight A D i) =
    (A*(n:ℝ)+2*A+B+D) * (∑ i ∈ Finset.range (n+1),
      p86_3j5_weight A B (n-i)*p86_3j5_weight A D i) := by
  let f := p86_3j5_weight A B
  let g := p86_3j5_weight A D
  change ((n:ℝ)+1)*(∑ i ∈ Finset.range (n+2), f (n+1-i)*g i) = _
  have split : ((n:ℝ)+1)*(∑ i ∈ Finset.range (n+2), f (n+1-i)*g i) =
      (∑ i ∈ Finset.range (n+2), ((n+1-i:ℕ):ℝ)*f (n+1-i)*g i) +
      (∑ i ∈ Finset.range (n+2), (i:ℝ)*f (n+1-i)*g i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n+1 := by have := Finset.mem_range.mp hi; omega
    rw [Nat.cast_sub hi']
    push_cast
    ring
  have hleft : (∑ i ∈ Finset.range (n+2), ((n+1-i:ℕ):ℝ)*f (n+1-i)*g i) =
      ∑ i ∈ Finset.range (n+1), (A*((n-i:ℕ):ℝ)+A+B)*f (n-i)*g i := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have he : n+1-i = (n-i)+1 := by have := Finset.mem_range.mp hi; omega
    rw [he, Nat.cast_add, Nat.cast_one]
    change (((n-i:ℕ):ℝ)+1)*p86_3j5_weight A B (n-i+1)*g i = _
    rw [p86_3j5_weight_step]
  have hright : (∑ i ∈ Finset.range (n+2), (i:ℝ)*f (n+1-i)*g i) =
      ∑ i ∈ Finset.range (n+1), (A*(i:ℝ)+A+D)*f (n-i)*g i := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have he : n+1-(i+1) = n-i := by omega
    rw [he, Nat.cast_add, Nat.cast_one]
    have hs := p86_3j5_weight_step A D i
    change ((i:ℝ)+1)*g (i+1) = _ at hs
    linear_combination f (n-i)*hs
  rw [split, hleft, hright, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
  rw [Nat.cast_sub hi']
  change _ = (A*(n:ℝ)+2*A+B+D)*(f (n-i)*g i)
  ring

theorem p86_3j9_reciprocal_weight (A B : ℝ) (n : ℕ) :
    p86_3j5_weight A (-2*A-B) n =
      p86_3j8_inverse (p86_3j5_weight A B) n := by
  apply p86_3j8_inverse_unique _ _ rfl
  intro k
  induction k with
  | zero => simp [p86_3j5_weight]
  | succ k ih =>
    have hs := p86_3j9_convolution_step A B (-2*A-B) k
    rw [ih] at hs
    have hz : (A*(k:ℝ)+2*A+B+(-2*A-B))*(if k = 0 then 1 else 0) = 0 := by
      split_ifs with h
      · subst k
        push_cast
        ring
      · ring
    rw [hz] at hs
    have hn : (k:ℝ)+1 ≠ 0 := by positivity
    simpa using (mul_eq_zero.mp hs).resolve_left hn

theorem p86_3j9_reciprocal_ode (A B : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*p86_3j8_inverse (p86_3j5_weight A B) (n+1) =
      (A*(n:ℝ)-(A+B))*p86_3j8_inverse (p86_3j5_weight A B) n := by
  rw [← p86_3j9_reciprocal_weight A B (n+1), ← p86_3j9_reciprocal_weight A B n]
  linear_combination p86_3j5_weight_step A (-2*A-B) n

theorem p86_3j9_chain_rule (A B z zp H Hp : ℝ)
    (hz : zp = 1-A*z^2)
    (hH : (1-A*z^2)*Hp = -(A+B)*H) :
    Hp*(2*z*zp) = -2*(A+B)*z*H := by
  rw [hz]
  linear_combination 2*z*hH

#print axioms p86_3j9_convolution_step
#print axioms p86_3j9_reciprocal_weight
#print axioms p86_3j9_reciprocal_ode
#print axioms p86_3j9_chain_rule
end
end Lanzarini
