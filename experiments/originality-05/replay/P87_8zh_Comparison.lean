import P87_8zh_Propagation
import P87_8zg_Propagation
namespace Lanzarini
noncomputable section

theorem p878zh_LK_nonneg (N : ℕ) (A : ℝ) (hA : 0 ≤ A) (r : ℕ) :
    0 ≤ p878zh_LK N A r := by
  unfold p878zh_LK p878zh_SK p878zg_LK
  positivity

theorem p878zh_LQ_nonneg (N : ℕ) (A : ℝ) (hA : 0 ≤ A) (r : ℕ) :
    0 ≤ p878zh_LQ N A r := by
  unfold p878zh_LQ p878zh_SQ p878zg_LQ
  positivity

theorem p878zh_error_le_previous (N : ℕ) (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (εK εQ : ℕ → ℝ) (m : ℕ) :
    p878zh_error N A β εK εQ m ≤ p878zg_error N A β εK εQ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [p878zh_error,p878zg_error]
    unfold p878zh_next p878zg_next
    let E := p878zh_error N A β εK εQ m
    let F := p878zg_error N A β εK εQ m
    have hE := p878zh_error_nonneg N A β εK εQ m
    have hF := p878zg_error_nonneg N A β εK εQ m
    have he : p878zh_edgeBound N A β (m+1) (εK (m+1)) E ≤ p878zg_edgeBound N A β (m+1) (εK (m+1)) F := by
      unfold p878zh_edgeBound p878zg_edgeBound
      apply div_le_div_of_nonneg_right _ (p878zg_edgeScale_pos β hβ (m+1) (by omega)).le
      apply add_le_add_left
      exact mul_le_mul (min_le_left _ _) ih (p878zh_error_nonneg N A β εK εQ m)
        (by unfold p878zg_LK; positivity)
    let X := max E (p878zh_edgeBound N A β (m+1) (εK (m+1)) E)
    let Y := max F (p878zg_edgeBound N A β (m+1) (εK (m+1)) F)
    have hXY : X ≤ Y := max_le_max ih he
    have hX : 0 ≤ X := hE.trans (le_max_left _ _)
    have hq : p878zh_diagBound N A β (m+1) (εQ (m+1)) X ≤ p878zg_diagBound N A β (m+1) (εQ (m+1)) Y := by
      unfold p878zh_diagBound p878zg_diagBound
      apply div_le_div_of_nonneg_right _ (p878zg_diagScale_pos β hβ (m+1) (by omega)).le
      apply add_le_add_left
      exact mul_le_mul (min_le_left _ _) hXY hX (by unfold p878zg_LQ; positivity)
    exact max_le_max hXY hq

-- Strict improvement for an explicit parameter regime, checked by Lean;
-- not a benchmark fitted to any data.
theorem p878zh_strict_example :
    p878zh_LK 6 1 4 < p878zg_LK 6 1 4 ∧
    p878zh_LQ 6 1 4 < p878zg_LQ 6 1 4 := by
  constructor <;> norm_num [p878zh_LK,p878zh_LQ,p878zh_SK,p878zh_SQ,p878zg_LK,p878zg_LQ,min_def]

#print axioms p878zh_LK_nonneg
#print axioms p878zh_LQ_nonneg
#print axioms p878zh_error_le_previous
#print axioms p878zh_strict_example
end
end Lanzarini
