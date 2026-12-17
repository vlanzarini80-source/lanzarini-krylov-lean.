import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega
namespace Lanzarini.Originality05

-- true is an ascent, false a descent.
def ups : List Bool → ℕ
  | [] => 0
  | a :: w => (if a then 1 else 0) + ups w

def downs : List Bool → ℕ
  | [] => 0
  | a :: w => (if a then 0 else 1) + downs w

def displacement : List Bool → ℤ
  | [] => 0
  | a :: w => (if a then 1 else -1) + displacement w

def turnsFrom : Bool → List Bool → ℕ
  | _, [] => 0
  | a, b :: w => (if a = b then 0 else 1) + turnsFrom b w

def turns : List Bool → ℕ
  | [] => 0
  | a :: w => turnsFrom a w

theorem up_down_length (w : List Bool) : ups w + downs w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [ups, downs] <;> omega

theorem displacement_counts (w : List Bool) : displacement w = (ups w : ℤ) - (downs w : ℤ) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [ups, downs, displacement, ih] <;> omega

theorem reflected_down_count (w : List Bool) (p j : ℕ)
    (hl : w.length = 2*p) (hd : displacement w = 2*(j : ℤ)) : downs w = p-j := by
  have h1 := up_down_length w
  have h2 := displacement_counts w
  omega

theorem turnsFrom_down_bound (a : Bool) (w : List Bool) :
    turnsFrom a w ≤ (if a then 0 else 1) + 2*downs w := by
  induction w generalizing a with
  | nil => simp [turnsFrom, downs]
  | cons b w ih =>
    have hb := ih b
    cases a <;> cases b <;> simp [turnsFrom, downs] at * <;> omega

theorem turnsFrom_up_bound (a : Bool) (w : List Bool) :
    turnsFrom a w ≤ (if a then 1 else 0) + 2*ups w := by
  induction w generalizing a with
  | nil => simp [turnsFrom, ups]
  | cons b w ih =>
    have hb := ih b
    cases a <;> cases b <;> simp [turnsFrom, ups] at * <;> omega

theorem turns_down_bound (w : List Bool) : turns w ≤ 2*downs w := by
  cases w with
  | nil => simp [turns, downs]
  | cons a w =>
    have h := turnsFrom_down_bound a w
    cases a <;> simp [turns, downs] at * <;> omega

theorem turns_up_bound (w : List Bool) : turns w ≤ 2*ups w := by
  cases w with
  | nil => simp [turns, ups]
  | cons a w =>
    have h := turnsFrom_up_bound a w
    cases a <;> simp [turns, ups] at * <;> omega

-- A concatenation can add at most one turn at the join.
theorem turnsFrom_append_bound (a : Bool) (u v : List Bool) :
    turnsFrom a (u++v) ≤ turnsFrom a u + turns v + 1 := by
  induction u generalizing a with
  | nil =>
    cases v with
    | nil => simp [turnsFrom, turns]
    | cons b v => cases a <;> cases b <;> simp [turnsFrom, turns] <;> omega
  | cons b u ih =>
    have h := ih b
    simp [turnsFrom] <;> omega

theorem turns_append_bound (u v : List Bool) : turns (u++v) ≤ turns u + turns v + 1 := by
  cases u with
  | nil => simp [turns]
  | cons a u => simpa [turns] using turnsFrom_append_bound a u v

-- When the cut has d downward steps before it and u upward steps after it,
-- the total change count is bounded by 2(d+u)+1.
theorem turns_split_bound (u v : List Bool) (k : ℕ) (hk : downs u + ups v ≤ k) :
    turns (u++v) ≤ 2*k+1 := by
  have h := turns_append_bound u v
  have hu := turns_down_bound u
  have hv := turns_up_bound v
  omega

#print axioms up_down_length
#print axioms displacement_counts
#print axioms reflected_down_count
#print axioms turnsFrom_down_bound
#print axioms turnsFrom_up_bound
#print axioms turns_down_bound
#print axioms turns_up_bound
#print axioms turnsFrom_append_bound
#print axioms turns_append_bound
#print axioms turns_split_bound
end Lanzarini.Originality05
