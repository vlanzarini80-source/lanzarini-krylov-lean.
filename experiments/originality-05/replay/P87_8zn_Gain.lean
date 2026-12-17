import P87_8zm_Optimal
namespace Lanzarini
noncomputable section
open scoped BigOperators

-- Affine comparison with max(1, slope) rather than 1+slope.
theorem p878zn_max_affine (u v E : ℝ) (hu : 0 ≤ u) (hE : 0 ≤ E) :
    max E (u+v*E) ≤ u+max 1 v*E := by
  apply max_le
  · have hh := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) v) hE
    linarith
  · exact add_le_add_left (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) v) hE) u

def p878zn_edgeSlope (N : ℕ) (A β : ℝ) (m : ℕ) : ℝ :=
  max 1 (p878zi_LK N A (2*m)/p878zg_edgeScale β m)
def p878zn_diagSlope (N : ℕ) (A β : ℝ) (m : ℕ) : ℝ :=
  max 1 (p878zi_LQ N A (2*m)/p878zg_diagScale β m)
def p878zn_stepGain (N : ℕ) (A β : ℝ) (m : ℕ) : ℝ :=
  p878zn_diagSlope N A β m*p878zn_edgeSlope N A β m
def p878zn_stepNoise (N : ℕ) (A β : ℝ) (m : ℕ) (eK eQ : ℝ) : ℝ :=
  eQ/p878zg_diagScale β m + p878zn_diagSlope N A β m*(eK/p878zg_edgeScale β m)

theorem p878zn_stepGain_pos (N : ℕ) (A β : ℝ) (m : ℕ) : 0 < p878zn_stepGain N A β m :=
  mul_pos ((by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _))
    ((by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _))

theorem p878zn_next_affine (N m : ℕ) (hm : 1 ≤ m) (hmN : m < N) (A β eK eQ E : ℝ)
    (hβ : 0 < β) (hk : 0 ≤ eK) (hq : 0 ≤ eQ) (hE : 0 ≤ E) :
    p878zi_next (fun _ : Fin N => β) A β m eK eQ E ≤
    p878zn_stepNoise N A β m eK eQ+p878zn_stepGain N A β m*E := by
  let X := max E (p878zi_edgeBound (fun _ : Fin N => β) A β m eK E)
  have hX : 0 ≤ X := hE.trans (le_max_left _ _)
  have hσ := p878zg_edgeScale_pos β hβ m hm
  have hτ := p878zg_diagScale_pos β hβ m hm
  have he : X ≤ eK/p878zg_edgeScale β m+p878zn_edgeSlope N A β m*E := by
    unfold X p878zi_edgeBound p878zn_edgeSlope
    rw [p878zj_const_edgeScale N m hm hmN β,add_div]
    simpa only [div_mul_eq_mul_div] using p878zn_max_affine (eK/p878zg_edgeScale β m)
      (p878zi_LK N A (2*m)/p878zg_edgeScale β m) E (by positivity) hE
  unfold p878zi_next
  change max X (p878zi_diagBound _ A β m eQ X) ≤ _
  unfold p878zi_diagBound
  rw [p878zj_const_diagScale N m hmN β,add_div]
  have hd : max X (eQ/p878zg_diagScale β m+p878zi_LQ N A (2*m)*X/p878zg_diagScale β m) ≤
      eQ/p878zg_diagScale β m+p878zn_diagSlope N A β m*X := by
    unfold p878zn_diagSlope
    simpa only [div_mul_eq_mul_div] using p878zn_max_affine (eQ/p878zg_diagScale β m)
      (p878zi_LQ N A (2*m)/p878zg_diagScale β m) X (by positivity) hX
  refine hd.trans ?_
  unfold p878zn_stepNoise p878zn_stepGain
  have hh := add_le_add_left (mul_le_mul_of_nonneg_left he
    (show 0 ≤ p878zn_diagSlope N A β m from (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _))) (eQ/p878zg_diagScale β m)
  exact hh.trans_eq (by ring)

def p878zn_affineGain (N : ℕ) (A β : ℝ) (εK εQ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => p878zn_stepNoise N A β (m+1) (εK (m+1)) (εQ (m+1))+
      p878zn_stepGain N A β (m+1)*p878zn_affineGain N A β εK εQ m

theorem p878zn_affine_majorizes (N : ℕ) (A β : ℝ) (hβ : 0 < β)
    (εK εQ : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (hk : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ εK j) (hq : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ εQ j) :
    p878zi_error (fun _ : Fin N => β) A β εK εQ m ≤ p878zn_affineGain N A β εK εQ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [p878zi_error,p878zn_affineGain]
    have h := ih (by omega) (fun j hj hjm => hk j hj (by omega)) (fun j hj hjm => hq j hj (by omega))
    exact (p878zn_next_affine N (m+1) (by omega) hmN A β _ _ _ hβ
      (hk _ (by omega) le_rfl) (hq _ (by omega) le_rfl) (p878zi_error_nonneg _ _ _ _ _ _)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left h (p878zn_stepGain_pos _ _ _ _).le) _)

-- Weighted inverse with an explicit gain-adaptive weight, not a factorial claim.
def p878zn_adaptiveWeight (A β R : ℝ) (m : ℕ) : ℝ :=
  1/(1+p878zl_gain A β R m)

theorem p878zn_adaptive_weights (A β R : ℝ) :
    p878zl_weights 1 (p878zn_adaptiveWeight A β R) (p878zn_adaptiveWeight A β R) := by
  have hh (n : ℕ) : 0 < p878zn_adaptiveWeight A β R n ∧ p878zn_adaptiveWeight A β R n ≤ 1 := by
    unfold p878zn_adaptiveWeight
    have hg := p878zl_gain_nonneg A β R n
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  exact ⟨by norm_num,hh,hh⟩

theorem p878zn_adaptive_inverse (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    p878zl_paramDist (p878zn_adaptiveWeight A β R) (p878zn_adaptiveWeight A β R) a b c d ≤
      p878zl_dataDist R a b c d := by
  have h (n : ℕ) : p878zn_adaptiveWeight A β R n * min (2*A) (p878zl_dataDist R a b c d*p878zl_gain A β R n)
      ≤ p878zl_dataDist R a b c d := by
    have hg := p878zl_gain_nonneg A β R n
    have hd := p878zl_data_nonneg R hR.le a b c d
    unfold p878zn_adaptiveWeight
    calc
      _ ≤ (1/(1+p878zl_gain A β R n))*(p878zl_dataDist R a b c d*p878zl_gain A β R n) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ _ := by
        rw [one_div,mul_comm,←div_eq_mul_inv]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
  exact p878zm_weighted_envelope A β R 1 _ hA hβ hR _ _ a b c d
    (p878zn_adaptive_weights A β R) ha hc h h

end
end Lanzarini
