
import P85_4opt3d_RealPhysicalMomentJets
import P85_3_GeneralPhysicalVarianceAndDeficitJets

namespace Lanzarini

set_option maxHeartbeats 2000000
set_option maxRecDepth 1024

open scoped BigOperators

/-!
P85.4 OPT3-E
Real Physical Variance and Deficit Jets

Arbitrary derivative order.
All six Jacobi parameters remain free.
No expected deficit coefficients.
-/

noncomputable def p85_opt3e_pair
    (X Y : ℕ → ℝ) :
    ℕ → ℕ → ℕ → ℝ
  | 0, i, j =>
      X i * Y j
  | k + 1, i, j =>
      p85_opt3e_pair X Y k (i + 1) j +
      p85_opt3e_pair X Y k i (j + 1)

theorem p85_opt3e_pair_bridge
    (X Y : ℕ → ℝ → ℝ)
    (k i j : ℕ) :
    p85_3_realPairJet X Y k i j 0 =
      p85_opt3e_pair
        (fun m => X m 0)
        (fun m => Y m 0)
        k i j := by
  induction k generalizing i j with
  | zero =>
      rfl
  | succ k ih =>
      simp only [
        p85_3_realPairJet,
        p85_opt3e_pair,
        ih
      ]

theorem p85_opt3e_K_bridge
    (p q r d e f : ℝ)
    (k : ℕ) :
    p85_3_KJet p q r d e f k 0 =
      p85_opt3d_K p q r d e f k := by
  unfold p85_3_KJet p85_opt3d_K
  exact p85_opt3d_moment_bridge
    p q r d e f
    (fun j : Fin 4 => (j.val : ℝ))
    k

theorem p85_opt3e_M2_bridge
    (p q r d e f : ℝ)
    (k : ℕ) :
    p85_3_M2Jet p q r d e f k 0 =
      p85_opt3d_M2 p q r d e f k := by
  unfold p85_3_M2Jet p85_opt3d_M2
  exact p85_opt3d_moment_bridge
    p q r d e f
    (fun j : Fin 4 => (j.val : ℝ) ^ 2)
    k

noncomputable def p85_opt3e_J
    (p q r d e f : ℝ)
    (k : ℕ) : ℝ :=
  p85_opt3d_K p q r d e f (k + 1)

theorem p85_opt3e_J_bridge
    (p q r d e f : ℝ)
    (k : ℕ) :
    p85_3_JJet p q r d e f k 0 =
      p85_opt3e_J p q r d e f k := by
  unfold p85_3_JJet p85_opt3e_J
  exact p85_opt3e_K_bridge
    p q r d e f (k + 1)

noncomputable def p85_opt3e_V
    (p q r d e f : ℝ)
    (k : ℕ) : ℝ :=
  p85_opt3d_M2 p q r d e f k -
    p85_opt3e_pair
      (p85_opt3d_K p q r d e f)
      (p85_opt3d_K p q r d e f)
      k 0 0

theorem p85_opt3e_V_bridge
    (p q r d e f : ℝ)
    (k : ℕ) :
    p85_3_VJet p q r d e f k 0 =
      p85_opt3e_V p q r d e f k := by
  unfold p85_3_VJet p85_opt3e_V
  rw [p85_opt3e_M2_bridge]
  rw [p85_opt3e_pair_bridge]

  have hK :
      (fun m : ℕ =>
        p85_3_KJet p q r d e f m 0) =
      p85_opt3d_K p q r d e f := by
    funext m
    exact p85_opt3e_K_bridge
      p q r d e f m

  rw [hK]

noncomputable def p85_opt3e_F
    (p q r d e f : ℝ)
    (k : ℕ) : ℝ :=
  4 * p ^ 2 *
    p85_opt3e_V p q r d e f k -
    p85_opt3e_pair
      (p85_opt3e_J p q r d e f)
      (p85_opt3e_J p q r d e f)
      k 0 0

theorem p85_opt3e_F_bridge
    (p q r d e f : ℝ)
    (k : ℕ) :
    p85_3_FJet p q r d e f k 0 =
      p85_opt3e_F p q r d e f k := by
  unfold p85_3_FJet p85_opt3e_F
  rw [p85_opt3e_V_bridge]
  rw [p85_opt3e_pair_bridge]

  have hJ :
      (fun m : ℕ =>
        p85_3_JJet p q r d e f m 0) =
      p85_opt3e_J p q r d e f := by
    funext m
    exact p85_opt3e_J_bridge
      p q r d e f m

  rw [hJ]

theorem p85_opt3e_physical_J
    (p q r d e f : ℝ)
    (k : ℕ) :
    iteratedDeriv k
      (p84_4c2_J p q r d e f) 0 =
      p85_opt3e_J p q r d e f k := by
  rw [p85_3_J_iteratedDeriv]
  exact p85_opt3e_J_bridge
    p q r d e f k

theorem p85_opt3e_physical_V
    (p q r d e f : ℝ)
    (k : ℕ) :
    iteratedDeriv k
      (p84_4c1_V p q r d e f) 0 =
      p85_opt3e_V p q r d e f k := by
  rw [p85_3_V_iteratedDeriv]
  exact p85_opt3e_V_bridge
    p q r d e f k

theorem p85_opt3e_physical_F
    (p q r d e f : ℝ)
    (k : ℕ) :
    iteratedDeriv k
      (p84_4c2_D p q r d e f) 0 =
      p85_opt3e_F p q r d e f k := by
  rw [p85_3_F_initialJet]
  exact p85_opt3e_F_bridge
    p q r d e f k

theorem p85_opt3e_DOI_base
    (p q r delta : ℝ)
    (k : ℕ) :
    iteratedDeriv k
      (p84_4c2_D p q r 0 0 delta) 0 =
      p85_opt3e_F p q r 0 0 delta k := by
  exact p85_opt3e_physical_F
    p q r 0 0 delta k

#print axioms p85_opt3e_pair_bridge
#print axioms p85_opt3e_K_bridge
#print axioms p85_opt3e_M2_bridge
#print axioms p85_opt3e_J_bridge
#print axioms p85_opt3e_V_bridge
#print axioms p85_opt3e_F_bridge
#print axioms p85_opt3e_physical_J
#print axioms p85_opt3e_physical_V
#print axioms p85_opt3e_physical_F
#print axioms p85_opt3e_DOI_base

end Lanzarini
