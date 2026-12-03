import P85_3_GeneralPhysicalVarianceAndDeficitJets
import Mathlib.Analysis.Calculus.Taylor

namespace Lanzarini

theorem p85_5a_V_differentiable_iteratedDeriv
    (p q r d e f : ℝ)
    (k : ℕ) :
    Differentiable ℝ
      (iteratedDeriv k
        (p84_4c1_V p q r d e f)) := by
  have h :
      iteratedDeriv k
        (p84_4c1_V p q r d e f) =
      p85_3_VJet p q r d e f k := by
    funext t
    exact p85_3_V_iteratedDeriv
      p q r d e f k t
  rw [h]
  intro t
  exact
    (p85_3_VJet_hasDerivAt
      p q r d e f k t).differentiableAt


theorem p85_5a_F_differentiable_iteratedDeriv
    (p q r d e f : ℝ)
    (k : ℕ) :
    Differentiable ℝ
      (iteratedDeriv k
        (p84_4c2_D p q r d e f)) := by
  have h :
      iteratedDeriv k
        (p84_4c2_D p q r d e f) =
      p85_3_FJet p q r d e f k := by
    funext t
    exact p85_3_F_iteratedDeriv
      p q r d e f k t
  rw [h]
  intro t
  exact
    (p85_3_FJet_hasDerivAt
      p q r d e f k t).differentiableAt


theorem p85_5a_V_contDiff
    (p q r d e f : ℝ)
    (n : ℕ) :
    ContDiff ℝ n
      (p84_4c1_V p q r d e f) := by
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro m hm
    exact
      (p85_5a_V_differentiable_iteratedDeriv
        p q r d e f m).continuous
  · intro m hm
    exact
      p85_5a_V_differentiable_iteratedDeriv
        p q r d e f m


theorem p85_5a_F_contDiff
    (p q r d e f : ℝ)
    (n : ℕ) :
    ContDiff ℝ n
      (p84_4c2_D p q r d e f) := by
  apply contDiff_nat_iff_iteratedDeriv.mpr
  constructor
  · intro m hm
    exact
      (p85_5a_F_differentiable_iteratedDeriv
        p q r d e f m).continuous
  · intro m hm
    exact
      p85_5a_F_differentiable_iteratedDeriv
        p q r d e f m


#print axioms p85_5a_V_differentiable_iteratedDeriv
#print axioms p85_5a_F_differentiable_iteratedDeriv
#print axioms p85_5a_V_contDiff
#print axioms p85_5a_F_contDiff

end Lanzarini
