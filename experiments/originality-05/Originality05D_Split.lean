import Mathlib
namespace Lanzarini.Originality05D
open Finset
noncomputable section

-- l is the forward length; k is the length of the reversed second half.
def joinWord {α : Type*} (k l : ℕ)
    (a : α × (Fin k → α) × (Fin l → α)) (r : Fin (l+k+1)) : α :=
  if h : r.val < l then a.2.2 ⟨r.val,h⟩
  else if h' : r.val = l then a.1
  else a.2.1 ⟨l+k-r.val, by omega⟩

def splitWord {α : Type*} (k l : ℕ) (w : Fin (l+k+1) → α) :
    α × (Fin k → α) × (Fin l → α) :=
  (w ⟨l,by omega⟩, fun r => w ⟨l+k-r.val,by omega⟩, fun r => w ⟨r.val,by omega⟩)

theorem split_join {α : Type*} (k l : ℕ) (a : α × (Fin k → α) × (Fin l → α)) :
    splitWord k l (joinWord k l a) = a := by
  rcases a with ⟨i,u,v⟩
  unfold splitWord
  congr 1
  · simp [joinWord]
  · apply Prod.ext
    · funext r
      simp only [joinWord]
      rw [dif_neg (by omega),dif_neg (by omega)]
      congr 1
      apply Fin.ext
      simp
      omega
    · funext r
      simp [joinWord,r.isLt]

theorem join_split {α : Type*} (k l : ℕ) (w : Fin (l+k+1) → α) :
    joinWord k l (splitWord k l w) = w := by
  funext r
  unfold joinWord
  split
  · rfl
  · split
    · rename_i h he
      simp only [splitWord]
      congr 1
      exact Fin.ext he.symm
    · simp only [splitWord]
      congr 1
      apply Fin.ext
      simp
      omega

def splitEquiv (α : Type*) (k l : ℕ) :
    (α × (Fin k → α) × (Fin l → α)) ≃ (Fin (l+k+1) → α) :=
  ⟨joinWord k l, splitWord k l, split_join k l, join_split k l⟩

theorem join_middle {α : Type*} (k l : ℕ)
    (a : α × (Fin k → α) × (Fin l → α)) :
    joinWord k l a ⟨l,by omega⟩ = a.1 := by simp [joinWord]

theorem join_start {α : Type*} (k l : ℕ)
    (a : α × (Fin k → α) × (Fin l → α)) :
    joinWord k l a ⟨0,by omega⟩ = if h : 0<l then a.2.2 ⟨0,h⟩ else a.1 := by
  by_cases h : 0<l
  · simp [joinWord,h]
  · have he : l=0 := by omega
    subst l
    simp [joinWord]

theorem join_end {α : Type*} (k l : ℕ)
    (a : α × (Fin k → α) × (Fin l → α)) :
    joinWord k l a ⟨l+k,by omega⟩ = if h : 0<k then a.2.1 ⟨0,h⟩ else a.1 := by
  by_cases h : 0<k
  · simp only [joinWord, dif_pos h]
    rw [dif_neg (by omega),dif_neg (by omega)]
    simp
  · have he : k=0 := by omega
    subst k
    simp [joinWord]

#print axioms split_join
#print axioms join_split
#print axioms join_middle
#print axioms join_start
#print axioms join_end
end
end Lanzarini.Originality05D
