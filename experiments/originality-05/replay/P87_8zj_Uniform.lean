import P87_8zi_Comparison
import P87_8zi_Noise
import P87_8zh_Sharp
namespace Lanzarini
noncomputable section

-- The constant-beta reference realizes the uniform lower scales.
theorem p878zj_const_edgeScale (N m : ℕ) (hm : 1 ≤ m) (hmN : m < N) (β : ℝ) :
    p878zi_edgeScale (fun _ : Fin N => β) β m = p878zg_edgeScale β m := by
  unfold p878zi_edgeScale p878zi_refEdge p878zg_edgeScale
  rw [dif_pos (show m-1 < N by omega),p878zh_const_product N (m-1) (by omega) β]
  ring

theorem p878zj_const_diagScale (N m : ℕ) (hmN : m < N) (β : ℝ) :
    p878zi_diagScale (fun _ : Fin N => β) m = p878zg_diagScale β m := by
  unfold p878zi_diagScale p878zg_diagScale
  rw [p878zh_const_product N m hmN.le β]

-- Reference-independent recurrence majorant using the new factorial constants,
-- but constant beta as the reference. This accounts for all admissible chains.
theorem p878zj_error_le_uniform {N : ℕ} (b : Fin N → ℝ)
    (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (εK εQ : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (hbp : ∀ i, i.val < m → β ≤ b i)
    (hK : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ εK j)
    (hQ : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ εQ j) :
    p878zi_error b A β εK εQ m ≤ p878zi_error (fun _ : Fin N => β) A β εK εQ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := ih (by omega) (fun i hi => hbp i (by omega))
      (fun j hj hkl => hK j hj (by omega)) (fun j hj hkl => hQ j hj (by omega))
    rw [p878zi_error,p878zi_error]
    unfold p878zi_next
    let E := p878zi_error b A β εK εQ m
    let F := p878zi_error (fun _ : Fin N => β) A β εK εQ m
    have hE : 0 ≤ E := p878zi_error_nonneg b A β εK εQ m
    have hF : 0 ≤ F := p878zi_error_nonneg _ A β εK εQ m
    have hσ := p878zi_edgeScale_ge b β hβ (m+1) (by omega) hmN hbp
    have hσ0 := p878zg_edgeScale_pos β hβ (m+1) (by omega)
    have hτ := p878zi_diagScale_ge b β hβ (m+1) (by omega) hmN hbp
    have hτ0 := p878zg_diagScale_pos β hβ (m+1) (by omega)
    have he : p878zi_edgeBound b A β (m+1) (εK (m+1)) E ≤ p878zi_edgeBound (fun _ : Fin N => β) A β (m+1) (εK (m+1)) F := by
      unfold p878zi_edgeBound
      rw [p878zj_const_edgeScale N (m+1) (by omega) hmN β]
      have hh := add_le_add_left (mul_le_mul_of_nonneg_left h (p878zi_LK_nonneg N A (by linarith) (2*(m+1)))) (εK (m+1))
      have hn : 0 ≤ εK (m+1)+p878zi_LK N A (2*(m+1))*F :=
        add_nonneg (hK _ (by omega) le_rfl) (mul_nonneg (p878zi_LK_nonneg N A (by linarith) _) hF)
      exact (div_le_div_of_nonneg_right hh (hσ0.le.trans hσ)).trans (div_le_div_of_nonneg_left hn hσ0 hσ)
    let X := max E (p878zi_edgeBound b A β (m+1) (εK (m+1)) E)
    let Y := max F (p878zi_edgeBound (fun _ : Fin N => β) A β (m+1) (εK (m+1)) F)
    have hXY : X ≤ Y := max_le_max h he
    have hY : 0 ≤ Y := hF.trans (le_max_left _ _)
    have hq : p878zi_diagBound b A β (m+1) (εQ (m+1)) X ≤ p878zi_diagBound (fun _ : Fin N => β) A β (m+1) (εQ (m+1)) Y := by
      unfold p878zi_diagBound
      rw [p878zj_const_diagScale N (m+1) hmN β]
      have hh := add_le_add_left (mul_le_mul_of_nonneg_left hXY (p878zi_LQ_nonneg N A (by linarith) (2*(m+1)))) (εQ (m+1))
      have hn : 0 ≤ εQ (m+1)+p878zi_LQ N A (2*(m+1))*Y :=
        add_nonneg (hQ _ (by omega) le_rfl) (mul_nonneg (p878zi_LQ_nonneg N A (by linarith) _) hY)
      exact (div_le_div_of_nonneg_right hh (hτ0.le.trans hτ)).trans (div_le_div_of_nonneg_left hn hτ0 hτ)
    exact max_le_max hXY hq

#print axioms p878zj_const_edgeScale
#print axioms p878zj_const_diagScale
#print axioms p878zj_error_le_uniform
end
end Lanzarini
