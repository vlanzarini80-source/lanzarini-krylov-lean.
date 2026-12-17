import Originality07_Final
namespace Lanzarini.Originality08
open Finset Filter
open Originality05C Originality05D Originality06 Originality07
open scoped Topology
noncomputable section

theorem rowTerm_mono (T S : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S) (p k : ℕ) :
    rowTerm T p k ≤ rowTerm S p k := by
  unfold rowTerm
  gcongr

-- Unlike 07, N is chosen before the perturbation amplitude a.
theorem bump_norm_uniform (A β η : ℝ) (hβ : 0 < β) (hA : β ≤ A) (hη : 0 < η) :
    ∃ N : ℕ, ∀ a : ℝ, β ≤ a → a ≤ A → ∀ R : ℝ, 0 < R → (β * R)^2 ≤ 3/2 → ∀ m : ℕ, N ≤ m+1 →
    originality02_KDist R (bumpChain a β m) (baseChain β) * gain β R m ≤
      (1+(A/β)^2 * η) * (factWeight m * (a^2-β^2)) := by
  let T := (A/β)^2
  have hT : 1 ≤ T := by
    have hh : 1 ≤ A/β := (le_div_iff₀ hβ).mpr (by simpa using hA)
    dsimp [T]
    nlinarith
  let r := min (1/2:ℝ) (η/4)
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1/2 := min_le_left _ _
  have hrη : r ≤ η/4 := min_le_right _ _
  obtain ⟨N0,B,hB,hcol⟩ := column_envelope T r hT hr0
  have ht : Tendsto (fun p : ℕ => B * (9/10:ℝ)^p * 9) atTop (𝓝 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_lt_one 0 (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (9/10:ℝ) < 1)
    simpa using (h.const_mul B).mul_const (9:ℝ)
  obtain ⟨N1,hN1⟩ := eventually_atTop.mp (ht.eventually_le_const (by positivity : 0 < η/2))
  refine ⟨max N0 N1,?_⟩
  intro a ha haA R hR hR2 m hm
  have ha0 : 0 < a := hβ.trans_le ha
  have hTa : (a/β)^2 ≤ T := by
    dsimp [T]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right haA hβ.le) 2
  let b := bumpChain a β m
  let d := baseChain β
  let X := factWeight m * (a^2-β^2)
  have hX : 0 ≤ X := mul_nonneg (factWeight_pos m).le (by nlinarith)
  let f : ℕ→ℝ := fun q => jetCell R b d q * gain β R m
  let g : ℕ→ℝ := fun k => T * X * (r^(k+1)+B * (9/10:ℝ)^(m+1) * (9/10:ℝ)^(k+1))
  have hf0 : ∀ q, 0 ≤ f q := by
    intro q
    dsimp [f]
    exact mul_nonneg (by unfold jetCell; positivity) (gain_pos β R hβ hR m).le
  have hgsum : HasSum g (T * X * (r/(1-r)+B * (9/10:ℝ)^(m+1) * 9)) := by
    have h1 := (hasSum_geometric_of_lt_one hr0.le (by linarith : r < 1)).mul_left r
    have h2 := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (9/10:ℝ) < 1)).mul_left (B * (9/10:ℝ)^(m+1) * (9/10:ℝ))
    convert (h1.add h2).mul_left (T * X) using 1
    · ext k
      dsimp [g]
      rw [pow_succ r, pow_succ (9/10:ℝ)]
      ring
    · ring_nf
  have hfg (k : ℕ) : f (k+(m+1)) ≤ g k := by
    have htail := bump_cell_tail a β R hβ ha hR m (k+1) (by omega)
    have hrow := hcol (m+1) (le_trans (le_max_left _ _) hm) (k+1) (by omega)
    have hbase : (β * R)^(2 * (k+1)) ≤ (3/2:ℝ)^(k+1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hR2 _
    have hrow0 : 0 ≤ rowTerm T (m+(k+1)+1) (k+1) := by unfold rowTerm; positivity
    have hrr : rowTerm T (m+(k+1)+1) (k+1) * (β * R)^(2 * (k+1)) ≤
        r^(k+1)+B * (9/10:ℝ)^(m+1) * (9/10:ℝ)^(k+1) := by
      exact (mul_le_mul_of_nonneg_left hbase hrow0).trans
        (by simpa [show m+1+(k+1) = m+(k+1)+1 by omega] using hrow)
    dsimp [f,g]
    rw [show k+(m+1) = m+(k+1) by omega]
    apply htail.trans
    have hhrow := rowTerm_mono ((a/β)^2) T (by positivity) hTa (m+(k+1)+1) (k+1)
    have hrow' : rowTerm ((a/β)^2) (m+(k+1)+1) (k+1) * (β*R)^(2*(k+1)) ≤
        rowTerm T (m+(k+1)+1) (k+1) * (β*R)^(2*(k+1)) :=
      mul_le_mul_of_nonneg_right hhrow (by positivity)
    have hleft := mul_le_mul_of_nonneg_right hTa hX
    exact (mul_le_mul hleft (hrow'.trans hrr) (by unfold rowTerm; positivity) (by positivity))
  have hs : Summable (fun k => f (k+(m+1))) :=
    Summable.of_nonneg_of_le (fun _ => hf0 _) hfg hgsum.summable
  have hf : Summable f := (summable_nat_add_iff (m+1)).1 hs
  have hz : ∑ q ∈ range m, f q = 0 := by
    apply sum_eq_zero
    intro q hq
    unfold f
    rw [bump_cell_zero a β R hβ ha hR m q (mem_range.mp hq),zero_mul]
  have hdiag : f m = X := bump_diag_exact a β R hβ ha hR m
  have hshift := hf.sum_add_tsum_nat_add (m+1)
  rw [sum_range_succ,hz,zero_add,hdiag] at hshift
  have hsum := hs.tsum_le_tsum hfg hgsum.summable
  rw [hgsum.tsum_eq] at hsum
  rw [KDist_eq_jetSum a β R hβ _ _ (bump_admissible a β hβ ha m) (base_admissible a β hβ ha)]
  change (∑' q, jetCell R b d q) * gain β R m ≤ _
  rw [←tsum_mul_right,←hshift]
  change X+∑' k, f (k+(m+1)) ≤ _
  have hrbound : r/(1-r) ≤ η/2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-r)).mpr
    nlinarith [mul_nonneg (show 0 ≤ η by linarith) (show 0 ≤ 1/2-r by linarith)]
  have htbound : r/(1-r)+B * (9/10:ℝ)^(m+1) * 9 ≤ η := by
    linarith [hN1 (m+1) (le_trans (le_max_right _ _) hm)]
  have ht' := mul_le_mul_of_nonneg_left htbound (mul_nonneg (by positivity : 0 ≤ T) hX)
  calc
    _ ≤ X+T * X * (r/(1-r)+B * (9/10:ℝ)^(m+1) * 9) := add_le_add_left hsum _
    _ ≤ X+T * X * η := add_le_add_left ht' _
    _ = _ := by dsimp [X,T]; ring

-- A lower bound from the actual diagonal cell, so no division by a vanishing norm.
theorem bump_norm_diag_lower (a β R : ℝ) (hβ : 0 < β) (ha : β ≤ a) (hR : 0 < R)
    (m : ℕ) :
    factWeight m * (a^2-β^2) ≤
      originality02_KDist R (bumpChain a β m) (baseChain β) * gain β R m := by
  have hc : jetCell R (bumpChain a β m) (baseChain β) m ≤
      originality02_KDist R (bumpChain a β m) (baseChain β) := by
    exact originality05_KDist_controls_raw a β R hβ hR.le _ _
      (bump_admissible a β hβ ha m) (base_admissible a β hβ ha) (m+1)
  rw [←bump_diag_exact a β R hβ ha hR m]
  exact mul_le_mul_of_nonneg_right hc (gain_pos β R hβ hR m).le

#print axioms rowTerm_mono
#print axioms bump_norm_uniform
#print axioms bump_norm_diag_lower
end
end Lanzarini.Originality08
