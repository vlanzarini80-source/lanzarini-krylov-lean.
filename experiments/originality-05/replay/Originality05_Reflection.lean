import Lean.Elab.Tactic.Omega
import Mathlib.Data.Int.Basic
namespace Lanzarini.Originality05

def firstHit (h : ℕ → ℤ) (j : ℤ) (t : ℕ) : Prop :=
  h t = j ∧ ∀ i : ℕ, i < t → h i ≠ j

def reflectAfter (h : ℕ → ℤ) (j : ℤ) (t : ℕ) : ℕ → ℤ :=
  fun i => if i ≤ t then h i else 2*j-h i

theorem firstHit_unique {h : ℕ → ℤ} {j : ℤ} {s t : ℕ}
    (hs : firstHit h j s) (ht : firstHit h j t) : s = t := by
  rcases hs with ⟨hs, hsb⟩
  rcases ht with ⟨ht, htb⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact htb s h hs
  · exact hsb t h ht

theorem reflection_firstHit {h : ℕ → ℤ} {j : ℤ} {t : ℕ}
    (ht : firstHit h j t) : firstHit (reflectAfter h j t) j t := by
  constructor
  · simpa [reflectAfter] using ht.1
  · intro i hi
    simpa [reflectAfter, Nat.le_of_lt hi] using ht.2 i hi

theorem reflection_involution (h : ℕ → ℤ) (j : ℤ) (t : ℕ) :
    reflectAfter (reflectAfter h j t) j t = h := by
  funext i
  by_cases hi : i ≤ t
  · simp [reflectAfter, hi]
  · simp [reflectAfter, hi] <;> omega

theorem reflection_injective_firstHit {h g : ℕ → ℤ} {j : ℤ} {s t : ℕ}
    (hs : firstHit h j s) (ht : firstHit g j t)
    (heq : reflectAfter h j s = reflectAfter g j t) : h = g := by
  have hs' := reflection_firstHit hs
  have ht' := reflection_firstHit ht
  rw [← heq] at ht'
  have he : s = t := firstHit_unique hs' ht'
  subst t
  calc
    h = reflectAfter (reflectAfter h j s) j s := (reflection_involution h j s).symm
    _ = reflectAfter (reflectAfter g j s) j s := by rw [heq]
    _ = g := reflection_involution g j s

theorem reflection_endpoint {h : ℕ → ℤ} {j : ℤ} {t N : ℕ}
    (hN : h N = 0) (htN : t < N) : reflectAfter h j t N = 2*j := by
  simp [reflectAfter, Nat.not_le.mpr htN, hN]

theorem reflection_step_before {h : ℕ → ℤ} {j : ℤ} {t i : ℕ}
    (hi : i+1 ≤ t) : reflectAfter h j t (i+1) - reflectAfter h j t i = h (i+1)-h i := by
  have hi' : i ≤ t := by omega
  simp [reflectAfter, hi, hi']

theorem reflection_step_after {h : ℕ → ℤ} {j : ℤ} {t i : ℕ}
    (ht : h t = j) (hi : t ≤ i) :
    reflectAfter h j t (i+1) - reflectAfter h j t i = -(h (i+1)-h i) := by
  have hi' : ¬ i+1 ≤ t := by omega
  by_cases he : i ≤ t
  · have eq : i = t := by omega
    subst i
    simp [reflectAfter, hi', ht] <;> omega
  · simp [reflectAfter, hi', he] <;> omega

#print axioms firstHit_unique
#print axioms reflection_firstHit
#print axioms reflection_involution
#print axioms reflection_injective_firstHit
#print axioms reflection_endpoint
#print axioms reflection_step_before
#print axioms reflection_step_after
end Lanzarini.Originality05
