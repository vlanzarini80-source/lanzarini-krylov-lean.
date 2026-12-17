import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace Lanzarini

-- Natural coordinates of a nearest-neighbour sequence, including stays.
def p878y_walkSteps (w : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i < k, w (i+1) ≤ w i + 1 ∧ w i ≤ w (i+1) + 1

theorem p878y_walk_segment (w : ℕ → ℕ) (k : ℕ)
    (h : p878y_walkSteps w k) (u l : ℕ) (hul : u+l ≤ k) :
    w (u+l) ≤ w u + l ∧ w u ≤ w (u+l) + l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h₁ := ih (by omega)
    have h₂ := h (u+l) (by omega)
    have he : u+(l+1) = u+l+1 := by omega
    rw [he]
    omega

-- Lemma 5.1: exact distance for a specified diagonal factor.
theorem p878y_specified_stay_distance (w : ℕ → ℕ) (k i n j : ℕ)
    (h : p878y_walkSteps w k) (h0 : w 0 = 0) (hk : w k = j)
    (hi : i < k) (hn : w i = n) (hn' : w (i+1) = n) :
    n+1+(n-j)+(j-n) ≤ k := by
  have h₁ := p878y_walk_segment w k h 0 i (by omega)
  have h₂ := p878y_walk_segment w k h (i+1) (k-(i+1)) (by omega)
  have he : i+1+(k-(i+1)) = k := by omega
  rw [he, hk, hn'] at h₂
  simp only [zero_add,h0,hn] at h₁
  omega

-- Each diagonal occurrence costs one step in addition to the displacement.
theorem p878y_walk_stay_count (w : ℕ → ℕ) (k : ℕ)
    (h : p878y_walkSteps w k) :
    w k + ((Finset.range k).filter (fun i => w (i+1) = w i)).card ≤ w 0+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpre : p878y_walkSteps w k := fun i hi => h i (by omega)
    have h₁ := ih hpre
    have h₂ := h k (by omega)
    rw [Finset.range_succ, Finset.filter_insert]
    by_cases hs : w (k+1) = w k
    · simp [hs, Finset.card_insert_of_notMem, Finset.mem_filter] at *
      omega
    · simp [hs]
      omega

-- In particular, q copies of the diagonal factor at site m cost q stays.
theorem p878y_diagonal_multiplicity (w : ℕ → ℕ) (k m : ℕ)
    (h : p878y_walkSteps w k) (h0 : w 0 = 0) (hk : w k = m) :
    m + ((Finset.range k).filter (fun i => w i = m ∧ w (i+1) = m)).card ≤ k := by
  have hs : (Finset.range k).filter (fun i => w i = m ∧ w (i+1) = m) ⊆
      (Finset.range k).filter (fun i => w (i+1) = w i) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1,hi.2.2.trans hi.2.1.symm⟩
  have hc := Finset.card_le_card hs
  have hd := p878y_walk_stay_count w k h
  omega

theorem p878y_no_second_diagonal_factor (w : ℕ → ℕ) (m : ℕ)
    (h : p878y_walkSteps w (m+1)) (h0 : w 0 = 0) (hk : w (m+1) = m) :
    ((Finset.range (m+1)).filter (fun i => w i = m ∧ w (i+1) = m)).card ≤ 1 := by
  have hb := p878y_diagonal_multiplicity w (m+1) m h h0 hk
  omega

-- Actual monomial in a Jacobi matrix-product expansion.
def p878y_walkMonomial {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (w : ℕ → Fin N) (k : ℕ) : ℂ :=
  ∏ i ∈ Finset.range k, A (w (i+1)) (w i)

theorem p878y_nonzero_monomial_steps {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (w : ℕ → Fin N) (k : ℕ) (hne : p878y_walkMonomial A w k ≠ 0) :
    p878y_walkSteps (fun i => (w i).val) k := by
  intro i hi
  by_contra hn
  have hz : A (w (i+1)) (w i) = 0 := hband _ _ (by push_neg at hn; omega)
  apply hne
  unfold p878y_walkMonomial
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) hz

theorem p878y_jacobi_monomial_distance {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (w : ℕ → Fin N) (k i n j : ℕ) (hne : p878y_walkMonomial A w k ≠ 0)
    (h0 : (w 0).val = 0) (hk : (w k).val = j)
    (hi : i < k) (hn : (w i).val = n) (hn' : (w (i+1)).val = n) :
    n+1+(n-j)+(j-n) ≤ k :=
  p878y_specified_stay_distance (fun i => (w i).val) k i n j
    (p878y_nonzero_monomial_steps A hband w k hne) h0 hk hi hn hn'

theorem p878y_jacobi_monomial_no_second {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hband : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (w : ℕ → Fin N) (m : ℕ) (hne : p878y_walkMonomial A w (m+1) ≠ 0)
    (h0 : (w 0).val = 0) (hk : (w (m+1)).val = m) :
    ((Finset.range (m+1)).filter
      (fun i => (w i).val = m ∧ (w (i+1)).val = m)).card ≤ 1 :=
  p878y_no_second_diagonal_factor (fun i => (w i).val) m
    (p878y_nonzero_monomial_steps A hband w (m+1) hne) h0 hk

#print axioms p878y_walk_segment
#print axioms p878y_specified_stay_distance
#print axioms p878y_walk_stay_count
#print axioms p878y_diagonal_multiplicity
#print axioms p878y_no_second_diagonal_factor
#print axioms p878y_nonzero_monomial_steps
#print axioms p878y_jacobi_monomial_distance
#print axioms p878y_jacobi_monomial_no_second
end Lanzarini
