import Originality06_Final
namespace Lanzarini.Originality07
open Finset Filter Set MeasureTheory intervalIntegral
open Originality05C Originality05D Originality06
open scoped Topology
noncomputable section

theorem bump_pivot_exact (a β : ℝ) (m : ℕ) (t : ℝ) :
    physicalJ (bumpChain a β m) (baseChain β) m t (Fin.last m) =
      pivotWeight m*(β^2)^m := by
  let S := univ.filter (fun i : Fin (m+1) => i.val < m)
  have hc : S.card=m := by
    have he : S=Finset.Iio (Fin.last m) := by
      ext i
      simp only [S,mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def,Fin.val_last]
    rw [he,Fin.card_Iio,Fin.val_last]
  unfold physicalJ
  rw [dyckJacobian_pivot m (cutSize m) (by unfold cutSize; omega)]
  change pivotWeight m*(∏ i ∈ S, sqSegment _ _ m t i)=_
  congr 1
  calc
    _ = ∏ _i ∈ S, β^2 := by
      apply prod_congr rfl
      intro i hi
      have hh := (mem_filter.mp hi).2
      have hne : i.val ≠ m := by omega
      simp [sqSegment,bump_gap,baseChain,hne]
    _ = _ := by rw [prod_const,hc]

theorem bump_mean_pivot_exact (a β : ℝ) (m : ℕ) :
    meanJ (bumpChain a β m) (baseChain β) m (Fin.last m) =
      pivotWeight m*(β^2)^m := by
  unfold meanJ
  simp_rw [bump_pivot_exact]
  simp

theorem bump_diag_exact (a β R : ℝ) (hβ : 0 < β) (ha : β≤a) (hR : 0 < R) (m : ℕ) :
    jetCell R (bumpChain a β m) (baseChain β) m*gain β R m =
      factWeight m*(a^2-β^2) := by
  rw [cell_gain_identity a β R hβ hR _ _ (bump_admissible a β hβ ha m)
    (base_admissible a β hβ ha) m, bump_weightedY_eq a β hβ ha m m]
  simp only [lt_self_iff_false,if_false,if_true]
  rw [bump_mean_pivot_exact,div_self (mul_ne_zero (pivotWeight_pos m).ne' (by positivity)),mul_one]
  exact abs_of_nonneg (mul_nonneg (factWeight_pos m).le (by nlinarith))

#print axioms bump_pivot_exact
#print axioms bump_mean_pivot_exact
#print axioms bump_diag_exact
end
end Lanzarini.Originality07
