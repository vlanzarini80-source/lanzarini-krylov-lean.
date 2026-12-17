import P87_8zi_Propagation
namespace Lanzarini
noncomputable section

-- Compare the entire adaptive recurrence with the certified previous one.
theorem p878zi_error_le_previous {N : ℕ} (b : Fin N → ℝ)
    (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (εK εQ : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (hbp : ∀ i, i.val < m → β ≤ b i)
    (hK : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ εK j)
    (hQ : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ εQ j) :
    p878zi_error b A β εK εQ m ≤ p878zh_error N A β εK εQ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := ih (by omega) (fun i hi => hbp i (by omega))
      (fun j hj hkl => hK j hj (by omega)) (fun j hj hkl => hQ j hj (by omega))
    rw [p878zi_error,p878zh_error]
    unfold p878zi_next p878zh_next
    let E := p878zi_error b A β εK εQ m
    let F := p878zh_error N A β εK εQ m
    have hE : 0 ≤ E := p878zi_error_nonneg b A β εK εQ m
    have hF : 0 ≤ F := p878zh_error_nonneg N A β εK εQ m
    have hσ := p878zi_edgeScale_ge b β hβ (m+1) (by omega) hmN hbp
    have hσ0 := p878zg_edgeScale_pos β hβ (m+1) (by omega)
    have hτ := p878zi_diagScale_ge b β hβ (m+1) (by omega) hmN hbp
    have hτ0 := p878zg_diagScale_pos β hβ (m+1) (by omega)
    have he : p878zi_edgeBound b A β (m+1) (εK (m+1)) E ≤ p878zh_edgeBound N A β (m+1) (εK (m+1)) F := by
      unfold p878zi_edgeBound p878zh_edgeBound
      have hh : εK (m+1)+p878zi_LK N A (2*(m+1))*E ≤ εK (m+1)+p878zh_LK N A (2*(m+1))*F :=
        add_le_add_left (mul_le_mul (min_le_left _ _) h hE (p878zh_LK_nonneg N A (by linarith) _)) _
      have hn : 0 ≤ εK (m+1)+p878zh_LK N A (2*(m+1))*F :=
        add_nonneg (hK _ (by omega) le_rfl) (mul_nonneg (p878zh_LK_nonneg N A (by linarith) _) hF)
      exact (div_le_div_of_nonneg_right hh (hσ0.le.trans hσ)).trans (div_le_div_of_nonneg_left hn hσ0 hσ)
    let X := max E (p878zi_edgeBound b A β (m+1) (εK (m+1)) E)
    let Y := max F (p878zh_edgeBound N A β (m+1) (εK (m+1)) F)
    have hXY : X ≤ Y := max_le_max h he
    have hX : 0 ≤ X := hE.trans (le_max_left _ _)
    have hY : 0 ≤ Y := hF.trans (le_max_left _ _)
    have hq : p878zi_diagBound b A β (m+1) (εQ (m+1)) X ≤ p878zh_diagBound N A β (m+1) (εQ (m+1)) Y := by
      unfold p878zi_diagBound p878zh_diagBound
      have hh : εQ (m+1)+p878zi_LQ N A (2*(m+1))*X ≤ εQ (m+1)+p878zh_LQ N A (2*(m+1))*Y :=
        add_le_add_left (mul_le_mul (min_le_left _ _) hXY hX (p878zh_LQ_nonneg N A (by linarith) _)) _
      have hn : 0 ≤ εQ (m+1)+p878zh_LQ N A (2*(m+1))*Y :=
        add_nonneg (hQ _ (by omega) le_rfl) (mul_nonneg (p878zh_LQ_nonneg N A (by linarith) _) hY)
      exact (div_le_div_of_nonneg_right hh (hτ0.le.trans hτ)).trans (div_le_div_of_nonneg_left hn hτ0 hτ)
    exact max_le_max hXY hq

-- Strict improvement in the same N=6,A=1,r=4 illustration.
theorem p878zi_factorial_example :
    p878zi_LK 6 1 4 = 864 ∧ p878zi_LQ 6 1 4 = 1080 := by
  constructor <;> norm_num [p878zi_LK,p878zi_LQ,p878zi_FK,p878zi_FQ,p878zh_LK,p878zh_LQ,p878zh_SK,p878zh_SQ,p878zg_LK,p878zg_LQ,min_def,Nat.factorial]

-- The denominators can increase strictly on a nonconstant or higher
-- coupling reference, independently of the direct factorial improvement.
theorem p878zi_adaptive_example :
    p878zi_edgeScale (fun _ : Fin 3 => 2) 1 2 = 2 ∧
    p878zi_diagScale (fun _ : Fin 3 => 2) 2 = 2/3 := by
  constructor <;> norm_num [p878zi_edgeScale,p878zi_diagScale,p878zi_refEdge,p878zg_D,p878zb_B,Finset.prod_range_succ]

#print axioms p878zi_error_le_previous
#print axioms p878zi_factorial_example
#print axioms p878zi_adaptive_example
end
end Lanzarini
