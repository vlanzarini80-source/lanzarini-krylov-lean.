import Originality06_Bump
import Originality06_Norm
namespace Lanzarini.Originality06
open Finset
open Originality05C Originality05D
noncomputable section

def gain (β R : ℝ) (q : ℕ) : ℝ :=
  β^2*((q:ℝ)+1)*(2*(q:ℝ)+1)/(β*R)^(2*(q+1))

theorem gain_pos (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (q : ℕ) :
    0 < gain β R q := by unfold gain; positivity

theorem gain_ratio (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (m k : ℕ) :
    gain β R m ≤ gain β R (m+k)*(β*R)^(2*k) := by
  unfold gain
  rw [show 2*(m+k+1)=2*(m+1)+2*k by omega,pow_add]
  have h0 : (β*R)^(2*k)≠0 := by positivity
  have he : β^2*((↑(m+k):ℝ)+1)*(2*(↑(m+k):ℝ)+1) /
      ((β*R)^(2*(m+1))*(β*R)^(2*k))*(β*R)^(2*k) =
      β^2*((↑(m+k):ℝ)+1)*(2*(↑(m+k):ℝ)+1)/(β*R)^(2*(m+1)) := by field_simp
  rw [he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  gcongr <;> linarith [show (0:ℝ)≤k by positivity]

theorem cell_gain_identity (A β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b)
    (hd : p878zl_admissible A β p878zk_flat d) (q : ℕ) :
    jetCell R b d q*gain β R q =
      |weightedY b d q| * (meanJ b d q (Fin.last q)/(pivotWeight q*(β^2)^q)) := by
  have hP := mean_pivot_pos A β hβ b d hb hd q
  have hF : 0 < factWeight q := factWeight_pos q
  unfold jetCell gain weightedY
  rw [abs_div,abs_mul,abs_of_pos hF,abs_of_pos hP]
  unfold factWeight pivotWeight
  rw [pivot_factorial_identity q]
  rw [mul_pow,show 2*(q+1)=2*q+2 by omega,pow_add β,pow_mul β 2 q]
  have hC : ((2*q).choose q:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (by omega : q ≤ 2*q)).ne'
  field_simp <;> ring

theorem bump_weightedY_eq (A β : ℝ) (hβ : 0 < β) (hA : β ≤ A) (m q : ℕ) :
    weightedY (bumpChain A β m) (baseChain β) q =
      if q < m then 0 else if q = m then factWeight m*(A^2-β^2)
      else weightedL (bumpChain A β m) (baseChain β) q m*(factWeight m*(A^2-β^2)) := by
  have he := normalized_secant A β hβ _ _ (bump_admissible A β hβ hA m)
    (base_admissible A β hβ hA) q
  rw [bump_weightedX] at he
  simp_rw [bump_weightedX] at he
  by_cases hlt : q < m
  · have hs : ∑ j ∈ range q, weightedL (bumpChain A β m) (baseChain β) q j*
          (if j=m then factWeight m*(A^2-β^2) else 0)=0 := by
      apply sum_eq_zero
      intro j hj
      have hh := mem_range.mp hj
      simp [show j≠m by omega]
    simp [hlt,show q≠m by omega,show ¬m < q by omega,hs] at he ⊢
    exact he.symm
  · by_cases heq : q=m
    · have hs : ∑ j ∈ range q, weightedL (bumpChain A β m) (baseChain β) q j*
          (if j=m then factWeight m*(A^2-β^2) else 0)=0 := by
        apply sum_eq_zero
        intro j hj
        have hh := mem_range.mp hj
        simp [show j≠m by omega]
      simp [heq,hs] at he ⊢
      exact he.symm
    · have hs : ∑ j ∈ range q, weightedL (bumpChain A β m) (baseChain β) q j*
          (if j=m then factWeight m*(A^2-β^2) else 0) =
          weightedL (bumpChain A β m) (baseChain β) q m*(factWeight m*(A^2-β^2)) := by
        rw [sum_eq_single m]
        · simp
        · intro j hj hne
          simp [hne]
        · intro hm
          exfalso
          exact hm (mem_range.mpr (by omega))
      simp [hlt,heq,show m < q by omega,hs] at he ⊢
      exact he.symm

theorem bump_cell_zero (A β R : ℝ) (hβ : 0 < β) (hA : β ≤ A) (hR : 0 < R)
    (m q : ℕ) (hq : q < m) : jetCell R (bumpChain A β m) (baseChain β) q=0 := by
  have he := cell_gain_identity A β R hβ hR _ _ (bump_admissible A β hβ hA m)
    (base_admissible A β hβ hA) q
  rw [bump_weightedY_eq A β hβ hA m q,if_pos hq,abs_zero,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right (gain_pos β R hβ hR q).ne'

theorem bump_cell_diag (A β R : ℝ) (hβ : 0 < β) (hA : β ≤ A) (hR : 0 < R) (m : ℕ) :
    jetCell R (bumpChain A β m) (baseChain β) m*gain β R m ≤ (A/β)^2*(factWeight m*(A^2-β^2)) := by
  have he := cell_gain_identity A β R hβ hR _ _ (bump_admissible A β hβ hA m)
    (base_admissible A β hβ hA) m
  rw [he,bump_weightedY_eq A β hβ hA m m]
  simp only [lt_self_iff_false,if_false,if_true]
  have hX : 0 ≤ factWeight m*(A^2-β^2) := mul_nonneg (factWeight_pos m).le (by nlinarith)
  rw [abs_of_nonneg hX,mul_comm ((A/β)^2)]
  apply mul_le_mul_of_nonneg_left _ hX
  exact (div_le_iff₀ (mul_pos (pivotWeight_pos m) (by positivity))).mpr
    (bump_mean_pivot_upper A β hβ hA m m)

theorem bump_cell_tail (A β R : ℝ) (hβ : 0 < β) (hA : β ≤ A) (hR : 0 < R)
    (m k : ℕ) (hk : 0 < k) :
    jetCell R (bumpChain A β m) (baseChain β) (m+k)*gain β R m ≤ ((A/β)^2*(factWeight m*(A^2-β^2)))*
      (rowTerm ((A/β)^2) (m+k+1) k*(β*R)^(2*k)) := by
  let b := bumpChain A β m
  let d := baseChain β
  let X := factWeight m*(A^2-β^2)
  let T := (A/β)^2
  have hX : 0 ≤ X := mul_nonneg (factWeight_pos m).le (by nlinarith)
  have hc : 0 ≤ jetCell R b d (m+k) := by unfold jetCell; positivity
  have he := cell_gain_identity A β R hβ hR _ _ (bump_admissible A β hβ hA m)
    (base_admissible A β hβ hA) (m+k)
  have hL := weightedL_bound A β hβ b d (bump_admissible A β hβ hA m)
    (base_admissible A β hβ hA) (m+k) m (by omega)
  rw [show m+k-m=k by omega] at hL
  have hY : |weightedY b d (m+k)| ≤ rowTerm T (m+k+1) k*X := by
    dsimp [b,d]
    rw [bump_weightedY_eq A β hβ hA m (m+k),if_neg (by omega),if_neg (by omega),abs_mul,abs_of_nonneg hX]
    exact mul_le_mul_of_nonneg_right hL hX
  have hp : 0 ≤ meanJ b d (m+k) (Fin.last (m+k))/(pivotWeight (m+k)*(β^2)^(m+k)) :=
    div_nonneg (mean_pivot_pos A β hβ _ _ (bump_admissible A β hβ hA m)
      (base_admissible A β hβ hA) (m+k)).le (mul_nonneg (pivotWeight_pos (m+k)).le (by positivity))
  have hP : meanJ b d (m+k) (Fin.last (m+k))/(pivotWeight (m+k)*(β^2)^(m+k)) ≤ T :=
    (div_le_iff₀ (mul_pos (pivotWeight_pos (m+k)) (by positivity))).mpr
      (bump_mean_pivot_upper A β hβ hA m (m+k))
  change jetCell R b d (m+k)*gain β R m ≤ _
  calc
    _ ≤ jetCell R b d (m+k)*(gain β R (m+k)*(β*R)^(2*k)) :=
      mul_le_mul_of_nonneg_left (gain_ratio β R hβ hR m k) hc
    _ = (jetCell R b d (m+k)*gain β R (m+k))*(β*R)^(2*k) := by ring
    _ ≤ _ := by
      rw [he]
      have hh := mul_le_mul hY hP hp (by unfold rowTerm; positivity)
      calc
        _ ≤ (rowTerm T (m+k+1) k*X*T)*(β*R)^(2*k) := mul_le_mul_of_nonneg_right hh (by positivity)
        _ = _ := by dsimp [T,X]; ring

#print axioms gain_pos
#print axioms gain_ratio
#print axioms cell_gain_identity
#print axioms bump_weightedY_eq
#print axioms bump_cell_zero
#print axioms bump_cell_diag
#print axioms bump_cell_tail
end
end Lanzarini.Originality06
