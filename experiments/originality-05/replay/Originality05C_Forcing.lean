import Mathlib
namespace Lanzarini.Originality05C
noncomputable section

theorem pivot_factorial_identity (q : ℕ) :
    (((2*(q+1)).factorial:ℕ):ℝ) =
      (2*((2*q).choose q:ℝ))*((q.factorial:ℝ)^2)*((q:ℝ)+1)*(2*q+1) := by
  have hc : ((2*q).choose q:ℝ)*(q.factorial:ℝ)*(q.factorial:ℝ) = ((2*q).factorial:ℝ) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (n:=2*q) (k:=q) (by omega)
    rw [show 2*q-q=q by omega] at hh
    exact_mod_cast hh
  rw [show 2*(q+1)=2*q+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  nlinarith [congrArg (fun r : ℝ => r*((q:ℝ)+1)*(2*q+1)) hc]

theorem squared_to_ordinary (β b d w D C : ℝ) (hβ : 0 < β) (hb : β ≤ b)
    (hd : β ≤ d) (hw : 0 ≤ w) (h : w*|b^2-d^2| ≤ C*D) :
    w*|b-d| ≤ (C/(2*β))*D := by
  have hs : 0 < b+d := by linarith
  have he : |b^2-d^2| = |b-d| * (b+d) := by
    rw [show b^2-d^2=(b-d)*(b+d) by ring, abs_mul, abs_of_pos hs]
  rw [he] at h
  have h1 : (w*|b-d|)*(2*β) ≤ C*D := by
    have hh := mul_le_mul_of_nonneg_left (show 2*β ≤ b+d by linarith)
      (mul_nonneg hw (abs_nonneg (b-d)))
    nlinarith
  have h2 : w*|b-d| ≤ C*D/(2*β) := (le_div_iff₀ (by positivity)).mpr h1
  convert h2 using 1 <;> ring

#print axioms pivot_factorial_identity
#print axioms squared_to_ordinary
end
end Lanzarini.Originality05C
