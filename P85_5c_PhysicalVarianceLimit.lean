import P85_4opt3e_RealPhysicalDeficitJets
import P85_5a_PhysicalSmoothness
import P85_5b_GeneralTaylorLimitBridge

open Filter Set
open scoped Topology BigOperators

namespace Lanzarini

set_option maxHeartbeats 2000000
set_option maxRecDepth 1024

theorem p85_5c_variance_zero
    (p q r d e f : ℝ) :
    iteratedDeriv 0
      (p84_4c1_V p q r d e f) 0 = 0 := by
  rw [p85_opt3e_physical_V]
  simp [p85_opt3e_V,
    p85_opt3e_pair,
    p85_opt3d_K_zero,
    p85_opt3d_M2_zero]


theorem p85_5c_variance_first
    (p q r d e f : ℝ) :
    iteratedDeriv 1
      (p84_4c1_V p q r d e f) 0 = 0 := by
  rw [p85_opt3e_physical_V]
  simp only [
    p85_opt3e_V,
    p85_opt3e_pair,
    Nat.reduceAdd,
    p85_opt3d_K_zero,
    mul_zero,
    zero_mul,
    add_zero,
    sub_zero
  ]
  rw [p85_opt3d_M2_explicit]

  have h01 :
      p85_opt3b_realState p q r d e f
        0 (1 : Fin 4) = 0 := by
    rw [p85_opt3b_real_zero]
    rfl

  have h02 :
      p85_opt3b_realState p q r d e f
        0 (2 : Fin 4) = 0 := by
    rw [p85_opt3b_real_zero]
    rfl

  have h03 :
      p85_opt3b_realState p q r d e f
        0 (3 : Fin 4) = 0 := by
    rw [p85_opt3b_real_zero]
    rfl

  simp only [
    p85_opt3c_probability,
    Finset.sum_range_succ,
    Finset.sum_range_zero,
    Nat.reduceAdd,
    Nat.reduceSub,
    h01, h02, h03
  ]
  <;> ring


theorem p85_5c_variance_second
    (p q r d e f : ℝ) :
    iteratedDeriv 2
      (p84_4c1_V p q r d e f) 0 =
        2 * p ^ 2 := by

  have h01 :
      p85_opt3b_realState p q r d e f
        0 (1 : Fin 4) = 0 := by
    rw [p85_opt3b_real_zero]
    rfl

  have h02 :
      p85_opt3b_realState p q r d e f
        0 (2 : Fin 4) = 0 := by
    rw [p85_opt3b_real_zero]
    rfl

  have h03 :
      p85_opt3b_realState p q r d e f
        0 (3 : Fin 4) = 0 := by
    rw [p85_opt3b_real_zero]
    rfl

  have h11 :
      p85_opt3b_realState p q r d e f
        1 (1 : Fin 4) = p := by
    rw [p85_opt3b_real_one]
    rfl

  have h12 :
      p85_opt3b_realState p q r d e f
        1 (2 : Fin 4) = 0 := by
    rw [p85_opt3b_real_one]
    rfl

  have h13 :
      p85_opt3b_realState p q r d e f
        1 (3 : Fin 4) = 0 := by
    rw [p85_opt3b_real_one]
    rfl

  have hchoose :
      Nat.choose 2 1 = 2 := by decide

  have hK1 :
      p85_opt3d_K p q r d e f 1 = 0 := by
    rw [p85_opt3d_K_explicit]
    simp only [
      p85_opt3c_probability,
      Finset.sum_range_succ,
      Finset.sum_range_zero,
      Nat.reduceAdd,
      Nat.reduceSub,
      h01, h02, h03
    ]
    <;> ring

  rw [p85_opt3e_physical_V]

  simp only [
    p85_opt3e_V,
    p85_opt3e_pair,
    Nat.reduceAdd,
    p85_opt3d_K_zero,
    hK1,
    mul_zero,
    zero_mul,
    add_zero,
    sub_zero
  ]

  rw [p85_opt3d_M2_explicit]

  simp only [
    p85_opt3c_probability,
    Finset.sum_range_succ,
    Finset.sum_range_zero,
    Nat.reduceAdd,
    Nat.reduceSub,
    h01, h02, h03,
    h11, h12, h13,
    hchoose
  ]

  norm_num [
    p85_opt3c_phase,
    pow_succ,
    Complex.I_mul_I,
    Complex.mul_re,
    Complex.mul_im,
    Complex.star_def,
    Complex.add_re,
    Complex.add_im,
    Complex.neg_re,
    Complex.neg_im
  ] <;> ring


theorem p85_5c_variance_lower_zeros
    (p q r d e f : ℝ)
    (k : ℕ)
    (hk : k < 2) :
    iteratedDeriv k
      (p84_4c1_V p q r d e f) 0 = 0 := by
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with h | h
  · subst k
    exact p85_5c_variance_zero p q r d e f
  · subst k
    exact p85_5c_variance_first p q r d e f


theorem p85_5c_physical_variance_limit
    (p q r d e f : ℝ) :
    Tendsto
      (fun t : ℝ =>
        p84_4c1_V p q r d e f t / t ^ 2)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (p ^ 2)) := by

  have h :=
    p85_5b_general_normalized_limit
      (p84_4c1_V p q r d e f)
      2
      (p85_5a_V_contDiff p q r d e f 2)
      (p85_5c_variance_lower_zeros
        p q r d e f)

  rw [p85_5c_variance_second] at h

  have hcoef :
      (2 * p ^ 2) /
        (Nat.factorial 2 : ℝ) = p ^ 2 := by
    norm_num [Nat.factorial] <;> ring

  rw [hcoef] at h
  exact h


#print axioms p85_5c_variance_zero
#print axioms p85_5c_variance_first
#print axioms p85_5c_variance_second
#print axioms p85_5c_variance_lower_zeros
#print axioms p85_5c_physical_variance_limit

end Lanzarini
