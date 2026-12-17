import Originality09_Necessary
namespace Lanzarini.Originality10
open Finset Originality05C Originality05D Originality06 Originality07 Originality09
noncomputable section

def normalizedPivot (β : ℝ) (b d : ℕ→ℝ) (n : ℕ) : ℝ :=
  meanJ b d n (Fin.last n)/(pivotWeight n*(β^2)^n)

def cellMass (R : ℝ) (b d : ℕ→ℝ) (n : ℕ) : ℝ :=
  jetCell R b d n/originality02_KDist R b d

theorem normalizedPivot_ge_one (A β : ℝ) (hβ : 0<β) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d) (n : ℕ) :
    1 ≤ normalizedPivot β b d n := by
  unfold normalizedPivot
  exact (le_div_iff₀ (mul_pos (pivotWeight_pos _) (by positivity))).mpr
    (by simpa using mean_pivot_lower A β hβ b d hb hd n)

theorem cellMass_bounds (A β R : ℝ) (hβ : 0<β) (hR : 0≤R) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (hD : 0<originality02_KDist R b d) (n : ℕ) :
    0 ≤ cellMass R b d n ∧ cellMass R b d n ≤ 1 := by
  unfold cellMass
  exact ⟨by unfold jetCell; positivity,
    (div_le_one hD).mpr (originality05_KDist_controls_raw A β R hβ hR b d hb hd (n+1))⟩

theorem distinct_cell_budget (A β R : ℝ) (hβ : 0<β) (hR : 0≤R) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (hD : 0<originality02_KDist R b d) (m n : ℕ) (hmn : m≠n) :
    cellMass R b d m+cellMass R b d n ≤ 1 := by
  let C := max 1 A
  have up (v : ℕ→ℝ) (hv : p878zl_admissible A β p878zk_flat v) :
      p878zl_admissible C β p878zk_flat v :=
    ⟨hv.1,fun j => (hv.2.1 j).trans (le_max_right _ _),
      fun j => ⟨(hv.2.2 j).1,(hv.2.2 j).2.trans (le_max_right _ _)⟩⟩
  let f := fun r => |p878zl_dataK p878zk_flat b p878zk_flat d r| *R^r
  have hs : Summable f :=
    (p878zl_channel_summable C β (le_max_left _ _) hβ _ _ _ _ (up b hb) (up d hd)).1 R hR
  have hcell (q : ℕ) : f (2*(q+1))=jetCell R b d q := by
    unfold f jetCell
    rw [rawGap_coeff A β hβ b d hb hd q,abs_div,abs_of_nonneg (by positivity : 0≤((2*(q+1)).factorial:ℝ))]
    ring
  have hh := hs.sum_le_tsum ({2*(m+1),2*(n+1)} : Finset ℕ) (fun r _ => by dsimp [f]; positivity)
  have hne : 2*(m+1)≠2*(n+1) := by omega
  rw [Finset.sum_pair hne,hcell,hcell] at hh
  unfold cellMass
  rw [←add_div]
  exact (div_le_one hD).mpr hh

-- Exact factorization of the normalized secant forcing, not an averaged normalized row.
theorem forcing_factorization (A β R : ℝ) (hβ : 0<β) (hR : 0<R) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (hD : 0<originality02_KDist R b d) (n : ℕ) :
    (β*R-1)^2*|weightedY b d n| /originality02_KDist R b d =
      ((β*R-1)^2*gain β R n)*cellMass R b d n/normalizedPivot β b d n := by
  have hp := normalizedPivot_ge_one A β hβ b d hb hd n
  have he := cell_gain_identity A β R hβ hR b d hb hd n
  change jetCell R b d n*gain β R n = |weightedY b d n| *normalizedPivot β b d n at he
  unfold cellMass
  have hp0 : normalizedPivot β b d n ≠ 0 := by linarith
  have hy : |weightedY b d n| = jetCell R b d n*gain β R n/normalizedPivot β b d n :=
    (eq_div_iff hp0).mpr he.symm
  rw [hy]
  ring

#print axioms normalizedPivot_ge_one
#print axioms cellMass_bounds
#print axioms distinct_cell_budget
#print axioms forcing_factorization
end
end Lanzarini.Originality10
