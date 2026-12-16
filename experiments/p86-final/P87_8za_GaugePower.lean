import P87_1_SemiInfiniteAnalytic
import Mathlib.Algebra.Ring.Commute
open scoped BigOperators ENNReal
namespace Lanzarini
noncomputable section

-- The actual semi-infinite action is a linear endomorphism of all sequences.
-- This algebraic representation makes no boundedness claim for H on ℓ².
def p878za_stepEnd (a b : ℕ → ℝ) : Module.End ℂ (ℕ → ℂ) where
  toFun := p871_step a b
  map_add' x y := by
    funext n
    by_cases hn : n=0 <;> simp [p871_step,hn] <;> ring
  map_smul' c x := by
    funext n
    by_cases hn : n=0 <;> simp [p871_step,hn] <;> ring

theorem p878za_stepEnd_shift (a b : ℕ → ℝ) (d : ℝ) :
    p878za_stepEnd (fun n => a n+d) b =
      p878za_stepEnd a b + (d : ℂ) • (1 : Module.End ℂ (ℕ → ℂ)) := by
  ext x n
  by_cases hn : n=0 <;> simp [p878za_stepEnd,p871_step,hn] <;> push_cast <;> ring

theorem p878za_stepEnd_power (a b : ℕ → ℝ) (k : ℕ) :
    (p878za_stepEnd a b ^ k) (p871_power a b 0) = p871_power a b k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change p878za_stepEnd a b ((p878za_stepEnd a b ^ k) (p871_power a b 0)) = _
    rw [ih]
    rfl

-- All coefficients of the gauge shifted power, with arbitrary real shift.
theorem p878za_power_gauge_binomial (a b : ℕ → ℝ) (d : ℝ) (k n : ℕ) :
    p871_power (fun j => a j+d) b k n =
      ∑ p ∈ Finset.antidiagonal k, (k.choose p.1 : ℂ) *
        (d : ℂ)^p.2 * p871_power a b p.1 n := by
  have he : p871_power (fun j => a j+d) b 0 = p871_power a b 0 := rfl
  rw [← p878za_stepEnd_power (fun j => a j+d) b k, he, p878za_stepEnd_shift]
  rw [(Commute.one_right (p878za_stepEnd a b)).smul_right (d:ℂ) |>.add_pow' k]
  rw [LinearMap.sum_apply]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [LinearMap.smul_apply,smul_pow,one_pow]
  change ((k.choose p.1) • ((p878za_stepEnd a b ^ p.1) (((d:ℂ)^p.2 • (1 : Module.End ℂ (ℕ → ℂ))) (p871_power a b 0)))) n = _
  rw [LinearMap.smul_apply,Module.End.one_apply,map_smul,p878za_stepEnd_power]
  simp [nsmul_eq_mul]
  ring

#print axioms p878za_stepEnd_shift
#print axioms p878za_stepEnd_power
#print axioms p878za_power_gauge_binomial
end
end Lanzarini
