import Originality05_Reflection
import Originality05_CountBound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
namespace Lanzarini.Originality05
open scoped BigOperators

def downSet (N : ℕ) (h : ℕ → ℤ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => h (i.val+1) < h i.val)

def unitSteps (N : ℕ) (h : ℕ → ℤ) : Prop :=
  ∀ i < N, h (i+1)-h i = 1 ∨ h (i+1)-h i = -1

theorem walk_eq_of_downSet {N : ℕ} {h g : ℕ → ℤ} (h0 : h 0 = g 0)
    (hh : unitSteps N h) (hg : unitSteps N g) (hs : downSet N h = downSet N g) :
    ∀ i ≤ N, h i = g i := by
  intro i hi
  induction i with
  | zero => exact h0
  | succ i ih =>
    have hp := ih (by omega)
    have hiN : i < N := by omega
    have he := congrArg (fun s : Finset (Fin N) => (⟨i,hiN⟩ : Fin N) ∈ s) hs
    have he' : (h (i+1) < h i) ↔ (g (i+1) < g i) := by simpa [downSet] using Iff.of_eq he
    have h1 := hh i hiN
    have h2 := hg i hiN
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

theorem walk_telescope (h : ℕ → ℤ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (h (i+1)-h i)) = h N-h 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem downSet_displacement {N : ℕ} {h : ℕ → ℤ} (hh : unitSteps N h) :
    h N-h 0 = (N : ℤ)-2*((downSet N h).card : ℤ) := by
  rw [← walk_telescope h N, ← Fin.sum_univ_eq_sum_range]
  have he (i : Fin N) : h (i.val+1)-h i.val = 1-2*(if h (i.val+1)<h i.val then (1:ℤ) else 0) := by
    have ht := hh i.val i.isLt
    rcases ht with ht | ht
    · have hnot : ¬ h (i.val+1)<h i.val := by omega
      simp [hnot, ht]
    · have hyes : h (i.val+1)<h i.val := by omega
      simp [hyes, ht]
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hc : (∑ i : Fin N, if h (i.val+1)<h i.val then (1:ℤ) else 0) = ((downSet N h).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [downSet]
  rw [hc]
  simp

theorem reflection_unitSteps {N : ℕ} {h : ℕ → ℤ} {j : ℤ} {t : ℕ}
    (ht : h t = j) (hh : unitSteps N h) : unitSteps N (reflectAfter h j t) := by
  intro i hi
  by_cases hb : i+1 ≤ t
  · rw [reflection_step_before hb]
    exact hh i hi
  · rw [reflection_step_after ht (by omega : t ≤ i)]
    rcases hh i hi with he | he <;> omega

-- The finite family is explicit; values after N are fixed to zero so a
-- path is determined by its N steps. No enumeration or compiler axioms.
theorem reflected_family_card_le_choose (p j : ℕ) (s : Finset (ℕ → ℤ))
    (cut : (ℕ → ℤ) → ℕ)
    (hpath : ∀ h ∈ s, h 0 = 0 ∧ h (2*p) = 0 ∧ unitSteps (2*p) h ∧
      (∀ i > 2*p, h i = 0) ∧ cut h < 2*p ∧ firstHit h (j : ℤ) (cut h)) :
    s.card ≤ (2*p).choose (p-j) := by
  classical
  let E := fun h : ℕ → ℤ => downSet (2*p) (reflectAfter h (j : ℤ) (cut h))
  have hc (h : ℕ → ℤ) (hh : h ∈ s) : (E h).card = p-j := by
    obtain ⟨h0,hN,hu,_,htN,ht⟩ := hpath h hh
    have hh' := downSet_displacement (reflection_unitSteps ht.1 hu)
    have hEnd := reflection_endpoint (j := (j : ℤ)) hN htN
    have hStart : reflectAfter h (j : ℤ) (cut h) 0 = 0 := by simp [reflectAfter,h0]
    change (downSet (2*p) (reflectAfter h (j : ℤ) (cut h))).card = p-j
    rw [hEnd,hStart] at hh'
    omega
  have hi : Set.InjOn E ↑s := by
    intro h hh g hg he
    obtain ⟨h0,hN,hu,htail,htN,ht⟩ := hpath h hh
    obtain ⟨g0,gN,gu,gtail,gtN,gt⟩ := hpath g hg
    have hStart : reflectAfter h (j : ℤ) (cut h) 0 = reflectAfter g (j : ℤ) (cut g) 0 := by simp [reflectAfter,h0,g0]
    have hEq := walk_eq_of_downSet hStart (reflection_unitSteps ht.1 hu) (reflection_unitSteps gt.1 gu) he
    apply reflection_injective_firstHit ht gt
    funext i
    by_cases hle : i ≤ 2*p
    · exact hEq i hle
    · have hiN : 2*p < i := by omega
      have hh' : ¬ i ≤ cut h := by omega
      have hg' : ¬ i ≤ cut g := by omega
      simp [reflectAfter,hh',hg',htail i hiN,gtail i hiN]
  exact card_le_choose_of_encoding (2*p) (p-j) s E hi hc

#print axioms walk_eq_of_downSet
#print axioms walk_telescope
#print axioms downSet_displacement
#print axioms reflection_unitSteps
#print axioms reflected_family_card_le_choose
end Lanzarini.Originality05
