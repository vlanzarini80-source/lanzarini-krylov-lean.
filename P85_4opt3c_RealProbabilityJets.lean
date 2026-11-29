import P85_2_GeneralPhysicalObservableJets
import P85_4opt3b_RealPhaseSeparation

namespace Lanzarini

set_option maxHeartbeats 2000000
set_option maxRecDepth 1024

open scoped BigOperators

noncomputable def p85_opt3c_phase
    (l m : ℕ) : ℝ :=
  (star ((-Complex.I) ^ l) *
    (-Complex.I) ^ m).re

theorem p85_opt3c_phase_zero :
    p85_opt3c_phase 0 0 = 1 := by
  norm_num [p85_opt3c_phase]

#print axioms p85_opt3c_phase_zero

theorem p85_opt3c_phase_period_left
    (l m : ℕ) :
    p85_opt3c_phase (l + 4) m =
      p85_opt3c_phase l m := by
  have h :
      (-Complex.I : ℂ) ^ 4 = 1 := by
    norm_num [pow_succ, Complex.I_mul_I]
  simp [p85_opt3c_phase, pow_add, h]

#print axioms p85_opt3c_phase_period_left

theorem p85_opt3c_phase_period_right
    (l m : ℕ) :
    p85_opt3c_phase l (m + 4) =
      p85_opt3c_phase l m := by
  have h :
      (-Complex.I : ℂ) ^ 4 = 1 := by
    norm_num [pow_succ, Complex.I_mul_I]
  simp [p85_opt3c_phase, pow_add, h]

#print axioms p85_opt3c_phase_period_right

theorem p85_opt3c_real_product
    (l m : ℕ)
    (x y : ℝ) :
    (star (((-Complex.I) ^ l) *
      (x : ℂ)) *
      (((-Complex.I) ^ m) *
        (y : ℂ))).re =
      p85_opt3c_phase l m * x * y := by
  simp only [p85_opt3c_phase, star_mul,
    Complex.star_def,
    Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

#print axioms p85_opt3c_real_product

theorem p85_opt3c_physical_component
    (p q r d e f : ℝ)
    (j : Fin 4)
    (k : ℕ) :
    p85_2_z 4
      (p84_a d e f)
      (p84_b p q r)
      p81_e0 j k 0 =
      (-Complex.I) ^ k *
        (p85_opt3b_realState
          p q r d e f k j : ℂ) := by
  have h :=
    p85_opt3b_physical_phase
      p q r d e f k
  have hj := congrFun h j
  rw [p80_1_state_iteratedDeriv] at hj
  exact hj

#print axioms p85_opt3c_physical_component

noncomputable def p85_opt3c_probability
    (p q r d e f : ℝ)
    (j : Fin 4)
    (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (k + 1),
    (Nat.choose k l : ℝ) *
      p85_opt3c_phase l (k - l) *
      p85_opt3b_realState
        p q r d e f l j *
      p85_opt3b_realState
        p q r d e f (k - l) j

/-!
Generic Pascal convolution.
The boundary term and shifted sum
are treated explicitly.
-/

theorem p85_opt3c_pascal_sum
    (k : ℕ) (F : ℕ → ℂ) :
    (∑ l ∈ Finset.range (k + 1),
      (Nat.choose k l : ℂ) * F (l + 1)) +
    (∑ l ∈ Finset.range (k + 1),
      (Nat.choose k l : ℂ) * F l) =
    ∑ l ∈ Finset.range (k + 2),
      (Nat.choose (k + 1) l : ℂ) * F l := by

  have hzero :
      (Nat.choose (k + 1) 0 : ℂ) * F 0 =
        (Nat.choose k 0 : ℂ) * F 0 := by
    simp

  have hright :
      (∑ l ∈ Finset.range (k + 1),
        (Nat.choose k l : ℂ) * F l) =
      (∑ l ∈ Finset.range (k + 1),
        (Nat.choose k (l + 1) : ℂ) *
          F (l + 1)) +
        (Nat.choose k 0 : ℂ) * F 0 := by

    have hz :
        Nat.choose k (k + 1) = 0 := by
      exact Nat.choose_eq_zero_of_lt (by omega)

    calc
      _ =
          (∑ l ∈ Finset.range (k + 2),
            (Nat.choose k l : ℂ) * F l) := by
              rw [Finset.sum_range_succ]
              simp [hz]
      _ = _ := by
              rw [Finset.sum_range_succ']

  rw [hright, Finset.sum_range_succ', hzero]

  have hs :
      (∑ l ∈ Finset.range (k + 1),
        (Nat.choose k l : ℂ) * F (l + 1)) +
      (∑ l ∈ Finset.range (k + 1),
        (Nat.choose k (l + 1) : ℂ) *
          F (l + 1)) =
      (∑ l ∈ Finset.range (k + 1),
        (Nat.choose (k + 1) (l + 1) : ℂ) *
          F (l + 1)) := by

    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring

  rw [← add_assoc, hs]

#print axioms p85_opt3c_pascal_sum

/-!
General finite Leibniz identity.
-/

theorem p85_opt3c_pair_binomial
    (z w : ℕ → ℝ → ℂ)
    (k i j : ℕ)
    (t : ℝ) :
    p85_2_pairJet z w k i j t =
      ∑ l ∈ Finset.range (k + 1),
        (Nat.choose k l : ℂ) *
          (star (z (i + l) t) *
            w (j + (k - l)) t) := by

  induction k generalizing i j with
  | zero =>
      simp [p85_2_pairJet]

  | succ k ih =>
      rw [p85_2_pairJet,
        ih (i + 1) j,
        ih i (j + 1)]

      let F : ℕ → ℂ := fun l =>
        star (z (i + l) t) *
          w (j + (k + 1 - l)) t

      have hL :
          (∑ l ∈ Finset.range (k + 1),
            (Nat.choose k l : ℂ) *
              (star (z (i + 1 + l) t) *
                w (j + (k - l)) t)) =
          ∑ l ∈ Finset.range (k + 1),
            (Nat.choose k l : ℂ) *
              F (l + 1) := by

        apply Finset.sum_congr rfl
        intro l hl

        have hi :
            i + 1 + l = i + (l + 1) := by
          omega

        have hk :
            k + 1 - (l + 1) = k - l := by
          omega

        simp only [F, hi, hk]

      have hR :
          (∑ l ∈ Finset.range (k + 1),
            (Nat.choose k l : ℂ) *
              (star (z (i + l) t) *
                w (j + 1 + (k - l)) t)) =
          ∑ l ∈ Finset.range (k + 1),
            (Nat.choose k l : ℂ) * F l := by

        apply Finset.sum_congr rfl
        intro l hl

        have hle : l ≤ k := by
          have hh := Finset.mem_range.mp hl
          omega

        have hj :
            j + 1 + (k - l) =
              j + (k + 1 - l) := by
          omega

        simp only [F, hj]

      rw [hL, hR]

      exact p85_opt3c_pascal_sum k F

#print axioms p85_opt3c_pair_binomial

/-!
Preserve the complex product before
taking its real part.
-/

theorem p85_opt3c_nat_mul_re
    (n : ℕ) (u : ℂ) :
    ((n : ℂ) * u).re =
      (n : ℝ) * u.re := by
  simp [Complex.mul_re]

#print axioms p85_opt3c_nat_mul_re

theorem p85_opt3c_probability_bridge
    (p q r d e f : ℝ)
    (j : Fin 4)
    (k : ℕ) :
    p85_2_probabilityJet
      4 (p84_a d e f)
      (p84_b p q r)
      p81_e0 j k 0 =
      p85_opt3c_probability
        p q r d e f j k := by

  unfold p85_2_probabilityJet
  unfold p85_opt3c_probability

  rw [p85_opt3c_pair_binomial]

  change Complex.reCLM _ = _
  rw [map_sum]

  apply Finset.sum_congr rfl
  intro l hl

  simp only [Nat.zero_add,
    p85_opt3c_physical_component,
    Complex.reCLM_apply]

  rw [p85_opt3c_nat_mul_re]
  rw [p85_opt3c_real_product]

  ring

#print axioms p85_opt3c_probability_bridge

theorem p85_opt3c_physical_probability
    (p q r d e f : ℝ)
    (j : Fin 4)
    (k : ℕ) :
    iteratedDeriv k
      (fun t : ℝ =>
        Complex.normSq
          (jacobiState 4
            (p84_a d e f)
            (p84_b p q r)
            t p81_e0 j)) 0 =
      p85_opt3c_probability
        p q r d e f j k := by

  rw [p85_2_probability_iteratedDeriv]

  exact p85_opt3c_probability_bridge
    p q r d e f j k

#print axioms p85_opt3c_physical_probability

end Lanzarini
