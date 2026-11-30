import P85_4opt3c_RealProbabilityJets

namespace Lanzarini

set_option maxHeartbeats 2000000
set_option maxRecDepth 1024

open scoped BigOperators

/-!
P85.4 OPT3-D1
Real Physical Moment Jets

Arbitrary derivative order.
Arbitrary real observable weights.
Explicit finite-index normalization.
No expected deficit coefficients.
-/

noncomputable def p85_opt3d_moment
    (p q r d e f : ℝ)
    (weight : Fin 4 → ℝ)
    (k : ℕ) : ℝ :=
  ∑ j : Fin 4,
    weight j *
      p85_opt3c_probability
        p q r d e f j k

theorem p85_opt3d_moment_bridge
    (p q r d e f : ℝ)
    (weight : Fin 4 → ℝ)
    (k : ℕ) :
    p85_2_momentJet
      4
      (p84_a d e f)
      (p84_b p q r)
      p81_e0
      weight k 0 =
    p85_opt3d_moment
      p q r d e f weight k := by
  unfold p85_2_momentJet
  unfold p85_opt3d_moment
  apply Finset.sum_congr rfl
  intro j hj
  rw [p85_opt3c_probability_bridge]

theorem p85_opt3d_physical_moment
    (p q r d e f : ℝ)
    (weight : Fin 4 → ℝ)
    (k : ℕ) :
    iteratedDeriv k
      (fun t : ℝ =>
        ∑ j : Fin 4,
          weight j *
            Complex.normSq
              (jacobiState 4
                (p84_a d e f)
                (p84_b p q r)
                t p81_e0 j)) 0 =
    p85_opt3d_moment
      p q r d e f weight k := by
  rw [p85_2_moment_iteratedDeriv]
  exact p85_opt3d_moment_bridge
    p q r d e f weight k

noncomputable def p85_opt3d_K
    (p q r d e f : ℝ)
    (k : ℕ) : ℝ :=
  p85_opt3d_moment
    p q r d e f
    (fun j : Fin 4 => (j.val : ℝ))
    k

noncomputable def p85_opt3d_M2
    (p q r d e f : ℝ)
    (k : ℕ) : ℝ :=
  p85_opt3d_moment
    p q r d e f
    (fun j : Fin 4 => (j.val : ℝ) ^ 2)
    k

theorem p85_opt3d_physical_K
    (p q r d e f : ℝ)
    (k : ℕ) :
    iteratedDeriv k
      (p84_4c1_K p q r d e f) 0 =
    p85_opt3d_K
      p q r d e f k := by
  rw [p85_2_K_iteratedDeriv]
  exact p85_opt3d_moment_bridge
    p q r d e f
    (fun j : Fin 4 => (j.val : ℝ))
    k

theorem p85_opt3d_physical_M2
    (p q r d e f : ℝ)
    (k : ℕ) :
    iteratedDeriv k
      (p84_4c1_M2 p q r d e f) 0 =
    p85_opt3d_M2
      p q r d e f k := by
  rw [p85_2_M2_iteratedDeriv]
  exact p85_opt3d_moment_bridge
    p q r d e f
    (fun j : Fin 4 => (j.val : ℝ) ^ 2)
    k

/-!
Explicit expansion of a four-site sum.
The function values remain arbitrary.
-/

private theorem opt3d_sum_four
    (g : Fin 4 → ℝ) :
    (∑ j : Fin 4, g j) =
      g 0 + g 1 + g 2 + g 3 := by
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  simp only [Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  have h1 :
      Fin.succ (0 : Fin 3) =
        (1 : Fin 4) := by decide
  have h2 :
      Fin.succ (Fin.succ (0 : Fin 2)) =
        (2 : Fin 4) := by decide
  have h3 :
      Fin.succ
        (Fin.succ
          (Fin.succ (0 : Fin 1))) =
        (3 : Fin 4) := by decide
  rw [h1, h2, h3]
  ring

theorem p85_opt3d_K_explicit
    (p q r d e f : ℝ)
    (k : ℕ) :
    p85_opt3d_K p q r d e f k =
      p85_opt3c_probability
        p q r d e f 1 k +
      2 * p85_opt3c_probability
        p q r d e f 2 k +
      3 * p85_opt3c_probability
        p q r d e f 3 k := by
  unfold p85_opt3d_K p85_opt3d_moment
  rw [opt3d_sum_four]
  change
    (0 : ℝ) *
      p85_opt3c_probability p q r d e f 0 k +
    1 *
      p85_opt3c_probability p q r d e f 1 k +
    2 *
      p85_opt3c_probability p q r d e f 2 k +
    3 *
      p85_opt3c_probability p q r d e f 3 k =
    _
  ring

theorem p85_opt3d_M2_explicit
    (p q r d e f : ℝ)
    (k : ℕ) :
    p85_opt3d_M2 p q r d e f k =
      p85_opt3c_probability
        p q r d e f 1 k +
      4 * p85_opt3c_probability
        p q r d e f 2 k +
      9 * p85_opt3c_probability
        p q r d e f 3 k := by
  unfold p85_opt3d_M2 p85_opt3d_moment
  rw [opt3d_sum_four]
  change
    (0 : ℝ)^2 *
      p85_opt3c_probability p q r d e f 0 k +
    (1 : ℝ)^2 *
      p85_opt3c_probability p q r d e f 1 k +
    (2 : ℝ)^2 *
      p85_opt3c_probability p q r d e f 2 k +
    (3 : ℝ)^2 *
      p85_opt3c_probability p q r d e f 3 k =
    _
  ring

theorem p85_opt3d_K_zero
    (p q r d e f : ℝ) :
    p85_opt3d_K p q r d e f 0 = 0 := by
  rw [← p85_opt3d_physical_K]
  simpa using
    p84_4c1_K_zero p q r d e f

theorem p85_opt3d_M2_zero
    (p q r d e f : ℝ) :
    p85_opt3d_M2 p q r d e f 0 = 0 := by
  rw [← p85_opt3d_physical_M2]
  simpa using
    p84_4c1_M2_zero p q r d e f

#print axioms p85_opt3d_moment_bridge
#print axioms p85_opt3d_physical_moment
#print axioms p85_opt3d_physical_K
#print axioms p85_opt3d_physical_M2
#print axioms p85_opt3d_K_explicit
#print axioms p85_opt3d_M2_explicit
#print axioms p85_opt3d_K_zero
#print axioms p85_opt3d_M2_zero

end Lanzarini
