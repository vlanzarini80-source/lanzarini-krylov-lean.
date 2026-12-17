import P87_8zl_Data
namespace Lanzarini
noncomputable section
open scoped BigOperators

-- A common finite bound W makes the sup norm finite on bounded sequences.
def p878zl_weights (W : ℝ) (w v : ℕ → ℝ) : Prop :=
  0 ≤ W ∧ (∀ n, 0 < w n ∧ w n ≤ W) ∧ (∀ n, 0 < v n ∧ v n ≤ W)

def p878zl_paramTerm (w v a b c d : ℕ → ℝ) (n : ℕ) : ℝ :=
  max (w n*|a n-c n|) (v n*|b (n+1)-d (n+1)|)

def p878zl_paramDist (w v a b c d : ℕ → ℝ) : ℝ :=
  sSup (Set.range (p878zl_paramTerm w v a b c d))

theorem p878zl_parameter_bounds (A β : ℝ) (hβ : 0 < β) (a b c d : ℕ → ℝ)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (n : ℕ) :
    |a n-c n| ≤ 2*A ∧ |b (n+1)-d (n+1)| ≤ 2*A := by
  have hh := abs_sub_le (a n) 0 (c n)
  have he := abs_sub_le (b (n+1)) 0 (d (n+1))
  simp only [sub_zero,zero_sub,abs_neg] at hh he
  exact ⟨by linarith [ha.2.1 n,hc.2.1 n],
    by linarith [p878zl_edge_abs A β hβ a b ha (n+1),p878zl_edge_abs A β hβ c d hc (n+1)]⟩

theorem p878zl_param_bdd (A β W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (w v a b c d : ℕ → ℝ) (hw : p878zl_weights W w v)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    BddAbove (Set.range (p878zl_paramTerm w v a b c d)) := by
  refine ⟨W*(2*A),?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨hda,hdb⟩ := p878zl_parameter_bounds A β hβ a b c d ha hc n
  unfold p878zl_paramTerm
  exact max_le
    (mul_le_mul (hw.2.1 n).2 hda (abs_nonneg _) hw.1)
    (mul_le_mul (hw.2.2 n).2 hdb (abs_nonneg _) hw.1)

theorem p878zl_param_le_iff (A β W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (w v a b c d : ℕ → ℝ) (hw : p878zl_weights W w v)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (E : ℝ) :
    p878zl_paramDist w v a b c d ≤ E ↔
      (∀ n, w n*|a n-c n| ≤ E) ∧ (∀ n, v n*|b (n+1)-d (n+1)| ≤ E) := by
  constructor
  · intro h
    have hh (n : ℕ) : p878zl_paramTerm w v a b c d n ≤ p878zl_paramDist w v a b c d :=
      le_csSup (p878zl_param_bdd A β W hA hβ w v a b c d hw ha hc) ⟨n,rfl⟩
    exact ⟨fun n => (le_max_left _ _).trans ((hh n).trans h),
      fun n => (le_max_right _ _).trans ((hh n).trans h)⟩
  · rintro ⟨hd,he⟩
    unfold p878zl_paramDist
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact max_le (hd n) (he n)

theorem p878zl_param_nonneg (A β W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (w v a b c d : ℕ → ℝ) (hw : p878zl_weights W w v)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    0 ≤ p878zl_paramDist w v a b c d := by
  have h := (p878zl_param_le_iff A β W hA hβ w v a b c d hw ha hc _).mp le_rfl
  exact (mul_nonneg (hw.2.1 0).1.le (abs_nonneg _)).trans (h.1 0)

theorem p878zl_param_zero_iff (A β W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (w v a b c d : ℕ → ℝ) (hw : p878zl_weights W w v)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    p878zl_paramDist w v a b c d=0 ↔
    a=c ∧ ∀ n, b (n+1)=d (n+1) := by
  constructor
  · intro h
    have hh := (p878zl_param_le_iff A β W hA hβ w v a b c d hw ha hc 0).mp h.le
    constructor
    · funext n
      apply sub_eq_zero.mp
      apply abs_eq_zero.mp
      exact le_antisymm (nonpos_of_mul_nonpos_right (hh.1 n) (hw.2.1 n).1) (abs_nonneg _)
    · intro n
      apply sub_eq_zero.mp
      apply abs_eq_zero.mp
      exact le_antisymm (nonpos_of_mul_nonpos_right (hh.2 n) (hw.2.2 n).1) (abs_nonneg _)
  · rintro ⟨rfl,h⟩
    refine le_antisymm ((p878zl_param_le_iff A β W hA hβ w v a b a d hw ha hc 0).mpr ?_)
      (p878zl_param_nonneg A β W hA hβ w v a b a d hw ha hc)
    exact ⟨fun _ => by simp,fun n => by simp [h n]⟩

theorem p878zl_param_symm (w v a b c d : ℕ → ℝ) :
    p878zl_paramDist w v a b c d=p878zl_paramDist w v c d a b := by
  have he : p878zl_paramTerm w v a b c d = p878zl_paramTerm w v c d a b := by
    funext n
    unfold p878zl_paramTerm
    rw [abs_sub_comm (a n) (c n),abs_sub_comm (b (n+1)) (d (n+1))]
  simp only [p878zl_paramDist,he]

theorem p878zl_param_triangle (A β W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (w v a b c d e f : ℕ → ℝ) (hw : p878zl_weights W w v)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (he : p878zl_admissible A β e f) :
    p878zl_paramDist w v a b e f ≤ p878zl_paramDist w v a b c d+p878zl_paramDist w v c d e f := by
  have h1 := (p878zl_param_le_iff A β W hA hβ w v a b c d hw ha hc _).mp le_rfl
  have h2 := (p878zl_param_le_iff A β W hA hβ w v c d e f hw hc he _).mp le_rfl
  apply (p878zl_param_le_iff A β W hA hβ w v a b e f hw ha he _).mpr
  constructor
  · intro n
    calc
      _ ≤ w n*(|a n-c n|+|c n-e n|) := mul_le_mul_of_nonneg_left (abs_sub_le ..) (hw.2.1 n).1.le
      _ = _ := by ring
      _ ≤ _ := add_le_add (h1.1 n) (h2.1 n)
  · intro n
    calc
      _ ≤ v n*(|b (n+1)-d (n+1)|+|d (n+1)-f (n+1)|) := mul_le_mul_of_nonneg_left (abs_sub_le ..) (hw.2.2 n).1.le
      _ = _ := by ring
      _ ≤ _ := add_le_add (h1.2 n) (h2.2 n)

#print axioms p878zl_parameter_bounds
#print axioms p878zl_param_bdd
#print axioms p878zl_param_le_iff
#print axioms p878zl_param_nonneg
#print axioms p878zl_param_zero_iff
#print axioms p878zl_param_symm
#print axioms p878zl_param_triangle
end
end Lanzarini
