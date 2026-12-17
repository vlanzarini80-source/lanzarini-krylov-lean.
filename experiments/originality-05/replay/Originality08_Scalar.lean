import Originality07_Scalar
import Mathlib.Tactic.GCongr
namespace Lanzarini.Originality08
open Originality07
noncomputable section

-- Two physically different depths lie within the same critical window.
def depth (u : ℝ) (s : ℕ) : ℕ := ⌊1/u⌋₊ - (s+1)

theorem depth_window (u : ℝ) (hu : 0 < u) (hu8 : u ≤ 1/8)
    (s : ℕ) (hs : s ≤ 1) :
    1-2*u ≤ ((depth u s:ℕ):ℝ)*u+u ∧
      ((depth u s:ℕ):ℝ)*u+u ≤ 1 := by
  let p := ⌊1/u⌋₊
  have hf : (p:ℝ) ≤ 1/u := Nat.floor_le (by positivity)
  have hf' : 1/u < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have hpU : (p:ℝ)*u ≤ 1 := (le_div_iff₀ hu).mp hf
  have hpL : 1-u ≤ (p:ℝ)*u := by
    have hh := (div_lt_iff₀ hu).mp hf'
    nlinarith
  have hp : 2 ≤ p := by
    by_contra! h
    have hc : (p:ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hc hu.le]
  have hcast : ((depth u s:ℕ):ℝ)+1 = (p:ℝ)-(s:ℝ) := by
    unfold depth
    change ((p-(s+1):ℕ):ℝ)+1 = _
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hsR : (s:ℝ) ≤ 1 := by exact_mod_cast hs
  have hs0 : 0 ≤ (s:ℝ) := by positivity
  have hprod : (((depth u s:ℕ):ℝ)+1)*u = (p:ℝ)*u-(s:ℝ)*u := by rw [hcast]; ring
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hsR hu.le,mul_nonneg hs0 hu.le]

theorem depth_distinct (u : ℝ) (hu : 0 < u) (hu8 : u ≤ 1/8) :
    depth u 0 ≠ depth u 1 := by
  let p := ⌊1/u⌋₊
  have hf : 1/u < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have hh := (div_lt_iff₀ hu).mp hf
  have hp : 2 ≤ p := by
    by_contra! h
    have hc : (p:ℝ) ≤ 1 := by exact_mod_cast (show p ≤ 1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hc hu.le]
  change p-(0+1) ≠ p-(1+1)
  omega

theorem gain_window_lower (β R : ℝ) (h : 1 < β*R) (hu8 : β*R-1 ≤ 1/8)
    (m : ℕ) (hlo : 1-2*(β*R-1) ≤ ((m:ℝ)+1)*(β*R-1))
    (hhi : ((m:ℝ)+1)*(β*R-1) ≤ 1) :
    β^2*(2*(1-2*(β*R-1))^2-(β*R-1))/Real.exp 2 ≤
      (β*R-1)^2*scalarGain β R m := by
  let u := β*R-1
  let p : ℝ := (m:ℝ)+1
  have hu : 0 < u := by dsimp [u]; linarith
  change u ≤ 1/8 at hu8
  change 1-2*u ≤ p*u at hlo
  change p*u ≤ 1 at hhi
  have hp2 : 2*(p*u)^2-u*(p*u) ≥ 2*(1-2*u)^2-u := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ 1-2*u by linarith) hlo 2
    nlinarith [mul_le_mul_of_nonneg_left hhi hu.le]
  have hnum : 0 ≤ β^2*(2*(1-2*u)^2-u) := by
    apply mul_nonneg (sq_nonneg β)
    nlinarith [sq_nonneg u]
  have hexp : (β*R)^(2*(m+1)) ≤ Real.exp 2 := by
    calc
      _ ≤ (Real.exp u)^(2*(m+1)) := pow_le_pow_left₀ (by linarith) (by
        dsimp [u]; linarith [Real.add_one_le_exp (β*R-1)]) _
      _ = Real.exp ((2*(m+1):ℕ)*u) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        dsimp [p] at hhi
        nlinarith
  change β^2*(2*(1-2*u)^2-u)/Real.exp 2 ≤ u^2*scalarGain β R m
  unfold scalarGain
  calc
    _ ≤ β^2*(2*(p*u)^2-u*(p*u))/Real.exp 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (sq_nonneg β)) (by positivity)
    _ ≤ β^2*(2*(p*u)^2-u*(p*u))/(β*R)^(2*(m+1)) :=
      div_le_div_of_nonneg_left (hnum.trans (mul_le_mul_of_nonneg_left hp2 (sq_nonneg β))) (by positivity) hexp
    _ = _ := by dsimp [p]; ring

#print axioms depth_window
#print axioms depth_distinct
#print axioms gain_window_lower
end
end Lanzarini.Originality08
