import Mathlib
namespace Lanzarini.Originality05D
open Finset
noncomputable section

def upCount (h : ℕ → ℕ) (N j : ℕ) : ℕ :=
  ((range N).filter (fun r => h r=j ∧ h (r+1)=j+1)).card

def downCount (h : ℕ → ℕ) (N j : ℕ) : ℕ :=
  ((range N).filter (fun r => h r=j+1 ∧ h (r+1)=j)).card

def stepUnit (h : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ r<N, h (r+1)=h r+1 ∨ h r=h (r+1)+1

theorem crossing_telescope (h : ℕ → ℕ) (N j : ℕ) (hu : stepUnit h N) :
    (upCount h N j : ℤ)-(downCount h N j : ℤ) =
      (if j < h N then (1:ℤ) else 0)-(if j < h 0 then 1 else 0) := by
  let f : ℕ → ℤ := fun r => if j<h r then 1 else 0
  have he (r : ℕ) (hr : r ∈ range N) :
      f (r+1)-f r = (if h r=j ∧ h (r+1)=j+1 then (1:ℤ) else 0) -
        (if h r=j+1 ∧ h (r+1)=j then 1 else 0) := by
    have hs := hu r (mem_range.mp hr)
    dsimp [f]
    split <;> split <;> split <;> split <;> omega
  have hh := Finset.sum_congr (s₁:=range N) rfl he
  rw [sum_range_sub, sum_sub_distrib, sum_boole, sum_boole] at hh
  exact hh.symm

theorem closed_crossing_balance (h : ℕ → ℕ) (N j : ℕ)
    (hu : stepUnit h N) (hc : h N=h 0) :
    upCount h N j = downCount h N j := by
  have he := crossing_telescope h N j hu
  rw [hc,sub_self] at he
  omega

theorem edge_hit_prefix (h : ℕ → ℕ) (N j i : ℕ)
    (hu : stepUnit h N) (h0 : h 0=0) (hj : upCount h N j ≠ 0) (hi : i≤j) :
    1 ≤ upCount h N i := by
  have hm : ((range N).filter (fun r => h r=j ∧ h (r+1)=j+1)).Nonempty :=
    card_pos.mp (Nat.pos_of_ne_zero hj)
  obtain ⟨r,hr⟩ := hm
  obtain ⟨hrn,_,hrj⟩ := mem_filter.mp hr
  have hprefix : stepUnit h (r+1) := fun t ht => hu t (by have := mem_range.mp hrn; omega)
  have he := crossing_telescope h (r+1) i hprefix
  simp [hrj,h0,show i<j+1 by omega] at he
  have hle : upCount h (r+1) i ≤ upCount h N i := by
    unfold upCount
    apply card_le_card
    intro t ht
    obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp ht1; have := mem_range.mp hrn; omega),ht2⟩
  omega

#print axioms crossing_telescope
#print axioms closed_crossing_balance
#print axioms edge_hit_prefix
end
end Lanzarini.Originality05D
