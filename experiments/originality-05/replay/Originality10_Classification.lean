import Originality10_Residual
import Originality10_Factors
import Originality10_Product
namespace Lanzarini.Originality10
open Finset Originality05C Originality05D Originality06 Originality07 Originality09
noncomputable section

def criticalScale (β R : ℝ) : ℝ := β*(β*R)^2/Real.exp 2
def gainFactor (β R : ℝ) (n : ℕ) : ℝ :=
  (β*R-1)^2*gain β R n/(2*β*criticalScale β R)
def pivotFactor (β : ℝ) (b d : ℕ→ℝ) (n : ℕ) : ℝ :=
  1/normalizedPivot β b d n
def bondFactor (β : ℝ) (b d : ℕ→ℝ) (n : ℕ) : ℝ :=
  2*β/(b (n+1)+d (n+1))
def totalDefect (β R : ℝ) (b d : ℕ→ℝ) (n : ℕ) : ℝ :=
  (1-gainFactor β R n)+(1-cellMass R b d n)+
  (1-pivotFactor β b d n)+(1-bondFactor β b d n)

theorem physical_factor_bounds (A β R : ℝ) (hβ : 0<β) (hR : 1<β*R) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (hD : 0<originality02_KDist R b d) (n : ℕ) :
    gainFactor β R n∈Set.Icc (0:ℝ) 1 ∧ cellMass R b d n∈Set.Icc (0:ℝ) 1 ∧
    pivotFactor β b d n∈Set.Icc (0:ℝ) 1 ∧ bondFactor β b d n∈Set.Icc (0:ℝ) 1 := by
  have hRp : 0<R := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hβ.le h; linarith
  have hP := normalizedPivot_ge_one A β hβ b d hb hd n
  have hS : 2*β ≤ b (n+1)+d (n+1) := by linarith [(hb.2.2 (n+1)).1,(hd.2.2 (n+1)).1]
  have hS0 : 0 < b (n+1)+d (n+1) := by linarith
  have hscale : 0<criticalScale β R := by unfold criticalScale; positivity
  have hG := gain_profile_upper β R hR n
  rw [scalarGain_eq] at hG
  have ht : 0≤((n:ℝ)+1)*(β*R-1)/(β*R) := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hR.le)) (by positivity)
  have hshape := (shape_deficit _ ht).2.2
  have hh : (2*β^2*(β*R)^2/Real.exp 2)*shape (((n:ℝ)+1)*(β*R-1)/(β*R)) ≤
      2*β*criticalScale β R := by
    unfold criticalScale
    calc
      _ ≤ (2*β^2*(β*R)^2/Real.exp 2)*1 := mul_le_mul_of_nonneg_left hshape (by positivity)
      _ = _ := by ring
  refine ⟨⟨?_,?_⟩,cellMass_bounds A β R hβ hRp.le b d hb hd hD n,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · unfold gainFactor; exact div_nonneg (mul_nonneg (sq_nonneg _) (gain_pos β R hβ hRp n).le) (by positivity)
  · unfold gainFactor; exact (div_le_one (by positivity)).mpr (hG.trans hh)
  · unfold pivotFactor; exact div_nonneg (by norm_num) (by linarith)
  · unfold pivotFactor; exact (div_le_one (by linarith)).mpr hP
  · unfold bondFactor; positivity
  · unfold bondFactor; exact (div_le_one hS0).mpr hS

-- Uniformly accurate product formula using the actual norm and actual mean pivot.
set_option maxHeartbeats 800000 in
theorem physical_product_approx (A β e : ℝ) (hβ : 0<β) (hA : β≤A) (he : 0<e) :
    ∃ δ : ℝ, 0<δ ∧ ∀ R : ℝ, 1<β*R → β*R-1≤δ →
    ∀ b d : ℕ→ℝ, p878zl_admissible A β p878zk_flat b →
    p878zl_admissible A β p878zk_flat d → 0<originality02_KDist R b d → ∀ n : ℕ,
    |coordRatio β R b d n-criticalScale β R*gainFactor β R n*cellMass R b d n*
      pivotFactor β b d n*bondFactor β b d n|≤e := by
  obtain ⟨δ,hδ,h⟩ := physical_uniform_residual A β (2*β*e) hβ hA (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro R hR hu b d hb hd hD n
  have hRp : 0<R := by by_contra! hh; have := mul_nonpos_of_nonneg_of_nonpos hβ.le hh; linarith
  let S := b (n+1)+d (n+1)
  let D := originality02_KDist R b d
  let u := β*R-1
  let Q := coordRatio β R b d n
  let F := criticalScale β R*gainFactor β R n*cellMass R b d n*
      pivotFactor β b d n*bondFactor β b d n
  have hS : 2*β≤S := by dsimp [S]; linarith [(hb.2.2 (n+1)).1,(hd.2.2 (n+1)).1]
  have hS0 : 0<S := by linarith
  have hP : 0<normalizedPivot β b d n := by linarith [normalizedPivot_ge_one A β hβ b d hb hd n]
  have hscale : 0<criticalScale β R := by unfold criticalScale; positivity
  have hX : u^2*|weightedX b d n| = Q*S*D := by
    rw [weightedX_abs_eq b d n hS0.le]
    dsimp [Q,coordRatio,S,D]
    field_simp [hD.ne'] <;> ring
  have hY : u^2*|weightedY b d n| = F*S*D := by
    have hh := forcing_factorization A β R hβ hRp b d hb hd hD n
    change u^2*|weightedY b d n| /D = (u^2*gain β R n)*cellMass R b d n/normalizedPivot β b d n at hh
    have hF : F*S = (u^2*gain β R n)*cellMass R b d n/normalizedPivot β b d n := by
      have hbond : bondFactor β b d n * S = 2*β := by
        change (2*β/S)*S=2*β
        exact div_mul_cancel₀ _ hS0.ne'
      calc
        F*S = criticalScale β R*gainFactor β R n*cellMass R b d n*
            pivotFactor β b d n*(bondFactor β b d n*S) := by dsimp [F]; ring
        _ = _ := by
          rw [hbond]
          unfold gainFactor pivotFactor
          dsimp [u]
          field_simp [hβ.ne',hscale.ne',hP.ne'] <;> ring
    rw [hF,←hh]
    field_simp [show D≠0 from hD.ne']
  have hr := h R hR hu b d hb hd hD n
  change |u^2*(|weightedX b d n|-|weightedY b d n|)| ≤ 2*β*e*D at hr
  rw [mul_sub,hX,hY,show Q*S*D-F*S*D=(Q-F)*(S*D) by ring,abs_mul,abs_of_pos (mul_pos hS0 hD)] at hr
  change |Q-F|≤e
  apply (le_of_mul_le_mul_right ?_ (mul_pos hS0 hD))
  calc
    _ ≤ 2*β*e*D := hr
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS he.le) hD.le
      nlinarith only [hh]

-- Two-sided quantitative characterization. All four deficits are nonnegative.
theorem physical_deficit_characterization (A β e : ℝ) (hβ : 0<β) (hA : β≤A) (he : 0<e) :
    ∃ δ : ℝ, 0<δ ∧ ∀ R : ℝ, 1<β*R → β*R-1≤δ →
    ∀ b d : ℕ→ℝ, p878zl_admissible A β p878zk_flat b →
    p878zl_admissible A β p878zk_flat d → 0<originality02_KDist R b d → ∀ n : ℕ,
    criticalScale β R*totalDefect β R b d n/4-e ≤ criticalScale β R-coordRatio β R b d n ∧
    criticalScale β R-coordRatio β R b d n ≤ criticalScale β R*totalDefect β R b d n+e := by
  obtain ⟨δ,hδ,h⟩ := physical_product_approx A β e hβ hA he
  refine ⟨δ,hδ,?_⟩
  intro R hR hu b d hb hd hD n
  obtain ⟨hg,hc,hp,hs⟩ := physical_factor_bounds A β R hβ hR b d hb hd hD n
  have hprod := product_deficit_bounds _ _ _ _ hg hc hp hs
  have hscale : 0≤criticalScale β R := by unfold criticalScale; positivity
  have hleft := mul_le_mul_of_nonneg_left hprod.1 hscale
  have hright := mul_le_mul_of_nonneg_left hprod.2 hscale
  have herr := abs_le.mp (h R hR hu b d hb hd hD n)
  unfold totalDefect
  constructor <;> nlinarith only [hleft,hright,herr.1,herr.2]

#print axioms physical_factor_bounds
#print axioms physical_product_approx
#print axioms physical_deficit_characterization
end
end Lanzarini.Originality10
