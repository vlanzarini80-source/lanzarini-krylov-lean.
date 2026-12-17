import Mathlib
namespace Lanzarini.Originality06
noncomputable section

-- For arbitrary required depth, the diagonal amplification has a quadratic lower bound.
theorem diagonal_quadratic_lower (N : ℕ) (x : ℝ) (hx : 0<x)
    (hx1 : x≤1/2) (hxN : x*(N:ℝ)≤1/2) :
    ∃ p : ℕ, N≤p ∧ 0<p ∧
      1/(4*Real.exp 1*x^2) ≤ (p:ℝ)*(2*p-1)/(1+x)^p := by
  let p := ⌊1/x⌋₊
  have hfloor : (p:ℝ)≤1/x := Nat.floor_le (by positivity)
  have hfloor' : 1/x<(p:ℝ)+1 := Nat.lt_floor_add_one _
  have hxinv : 2≤1/x := by
    apply (le_div_iff₀ hx).mpr
    linarith
  have hpR : 1/(2*x)≤(p:ℝ) := by
    have hh : 1/x-1≤(p:ℝ) := by linarith
    have he : 1/(2*x)≤1/x-1 := by
      field_simp
      linarith
    exact he.trans hh
  have hpN : N≤p := by
    exact_mod_cast (show (N:ℝ)≤p from
      ((le_div_iff₀ (by positivity : 0<2*x)).mpr (by nlinarith)).trans hpR)
  have hp : 0<p := by
    exact_mod_cast (show (0:ℝ)<p from lt_of_lt_of_le (by positivity) hpR)
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hp
  have hpx : (p:ℝ)*x≤1 := (le_div_iff₀ hx).mp hfloor
  have hexp : (1+x)^p≤Real.exp 1 := by
    calc
      _ ≤ (Real.exp x)^p := pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp x) _
      _ = Real.exp (x*p) := by rw [mul_comm x, Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hpx])
  refine ⟨p,hpN,hp,?_⟩
  have hsq : (1/(2*x))^2≤(p:ℝ)^2 := pow_le_pow_left₀ (by positivity) hpR 2
  have hnum : 1/(4*x^2)≤(p:ℝ)*(2*p-1) := by
    have he : (1/(2*x))^2=1/(4*x^2) := by ring
    rw [he] at hsq
    nlinarith [mul_nonneg (show 0≤(p:ℝ) by positivity) (sub_nonneg.mpr hp1)]
  calc
    _ = (1/(4*x^2))/Real.exp 1 := by ring
    _ ≤ ((p:ℝ)*(2*p-1))/Real.exp 1 := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by positivity) (by linarith)) (by positivity) hexp

#print axioms diagonal_quadratic_lower
end
end Lanzarini.Originality06
