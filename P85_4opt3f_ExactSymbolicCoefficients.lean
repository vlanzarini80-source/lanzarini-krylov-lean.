
import P85_4opt3e_RealPhysicalDeficitJets

namespace Lanzarini

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

open scoped BigOperators

/-!
P85.4 OPT3-F
Exact Symbolic Coefficient Evaluation.

Physical initial derivatives.
Real polynomial state recursion.
Exact probability convolution.
No expected coefficients in the evaluator.
-/

theorem p85_opt3f_state_three
    (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 3 =
      ![
        d * p^2,
        p^3 + d^2*p + q^2*p,
        d*q*p + e*q*p,
        r*q*p
      ] := by
  rw [p85_opt3b_real_succ]
  rw [p85_opt3b_real_two]
  funext j
  fin_cases j <;>
    simp [p85_opt3b_realStep] <;> ring


theorem p85_opt3f_state_four_base
    (p q r delta : ℝ) :
    p85_opt3b_realState p q r 0 0 delta 4 =
      ![
        p^4 + p^2*q^2,
        0,
        p^3*q + p*q^3 + p*q*r^2,
        delta*r*q*p
      ] := by
  rw [p85_opt3b_real_succ]
  rw [p85_opt3f_state_three]
  funext j
  fin_cases j <;>
    simp [p85_opt3b_realStep] <;> ring


/-!
Evaluation of the real state and phase convolution.
The recurrence contains no target deficit coefficient.
-/

macro "p85_opt3f_eval" : tactic =>
  `(tactic|
    (simp only [
      p85_opt3e_F,
      p85_opt3e_V,
      p85_opt3e_J,
      p85_opt3e_pair,
      Nat.reduceAdd
    ]
    <;>
    simp only [
      p85_opt3d_K_explicit,
      p85_opt3d_M2_explicit
    ]
    <;>
    simp only [
      p85_opt3c_probability,
      Finset.sum_range_succ,
      Finset.sum_range_zero,
      Nat.reduceAdd,
      Nat.reduceSub
    ]
    <;>
    norm_num [
      p85_opt3c_phase,
      p85_opt3b_realState,
      p85_opt3b_realStep,
      pow_succ,
      Complex.I_mul_I,
      Complex.mul_re,
      Complex.mul_im,
      Complex.star_def,
      Complex.add_re,
      Complex.add_im,
      Complex.neg_re,
      Complex.neg_im
    ]
    <;> ring))


theorem p85_opt3f_variance_second
    (p q r d e f : ℝ) :
    iteratedDeriv 2
      (p84_4c1_V p q r d e f) 0 =
      2 * p^2 := by

  rw [p85_opt3e_physical_V]

  p85_opt3f_eval


theorem p85_opt3f_deficit_zero
    (p q r delta : ℝ) :
    iteratedDeriv 0
      (p84_4c2_D p q r 0 0 delta) 0 = 0 := by
  rw [p85_opt3e_physical_F]
  p85_opt3f_eval


theorem p85_opt3f_deficit_first
    (p q r delta : ℝ) :
    iteratedDeriv 1
      (p84_4c2_D p q r 0 0 delta) 0 = 0 := by
  rw [p85_opt3e_physical_F]
  p85_opt3f_eval


theorem p85_opt3f_deficit_second
    (p q r delta : ℝ) :
    iteratedDeriv 2
      (p84_4c2_D p q r 0 0 delta) 0 = 0 := by
  rw [p85_opt3e_physical_F]
  p85_opt3f_eval


theorem p85_opt3f_deficit_third
    (p q r delta : ℝ) :
    iteratedDeriv 3
      (p84_4c2_D p q r 0 0 delta) 0 = 0 := by
  rw [p85_opt3e_physical_F]
  p85_opt3f_eval


theorem p85_opt3f_deficit_fourth
    (p q r delta : ℝ) :
    iteratedDeriv 4
      (p84_4c2_D p q r 0 0 delta) 0 = 0 := by
  rw [p85_opt3e_physical_F]
  p85_opt3f_eval


theorem p85_opt3f_deficit_fifth
    (p q r delta : ℝ) :
    iteratedDeriv 5
      (p84_4c2_D p q r 0 0 delta) 0 = 0 := by
  rw [p85_opt3e_physical_F]
  p85_opt3f_eval


theorem p85_opt3f_deficit_sixth
    (p q r delta : ℝ) :
    iteratedDeriv 6
      (p84_4c2_D p q r 0 0 delta) 0 = 0 := by
  rw [p85_opt3e_physical_F]
  p85_opt3f_eval


theorem p85_opt3f_deficit_seventh
    (p q r delta : ℝ) :
    iteratedDeriv 7
      (p84_4c2_D p q r 0 0 delta) 0 = 0 := by
  rw [p85_opt3e_physical_F]
  p85_opt3f_eval


theorem p85_opt3f_deficit_eighth
    (p q r delta : ℝ) :
    iteratedDeriv 8
      (p84_4c2_D p q r 0 0 delta) 0 =
      280 * p^4 * q^2 *
        (4 * (r^2 - 3*q^2 + 3*p^2)^2 +
          r^2 * delta^2) := by

  rw [p85_opt3e_physical_F]

  p85_opt3f_eval


theorem p85_opt3f_eighth_taylor_coefficient
    (p q r delta : ℝ) :
    iteratedDeriv 8
      (p84_4c2_D p q r 0 0 delta) 0 /
      (Nat.factorial 8 : ℝ) =
      p^4 * q^2 *
        (4 * (r^2 - 3*q^2 + 3*p^2)^2 +
          r^2 * delta^2) / 144 := by

  rw [p85_opt3f_deficit_eighth]

  norm_num [Nat.factorial]

  <;> ring


#print axioms p85_opt3f_state_three
#print axioms p85_opt3f_state_four_base
#print axioms p85_opt3f_variance_second
#print axioms p85_opt3f_deficit_zero
#print axioms p85_opt3f_deficit_first
#print axioms p85_opt3f_deficit_second
#print axioms p85_opt3f_deficit_third
#print axioms p85_opt3f_deficit_fourth
#print axioms p85_opt3f_deficit_fifth
#print axioms p85_opt3f_deficit_sixth
#print axioms p85_opt3f_deficit_seventh
#print axioms p85_opt3f_deficit_eighth
#print axioms p85_opt3f_eighth_taylor_coefficient

end Lanzarini
