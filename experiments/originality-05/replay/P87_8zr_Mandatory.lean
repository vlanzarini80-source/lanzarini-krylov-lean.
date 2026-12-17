import P87_8zr_WalkCount
import Mathlib.Data.Finset.Card
namespace Lanzarini

-- 0 = ascending, 1 = descending, 2 = stationary (diagonal step).
def p878zr_displacement (w : List (Fin 3)) : ℤ :=
  (w.count 0 : ℤ) - (w.count 1 : ℤ)

def p878zr_mandatory (m : ℕ) : List (Fin 3) :=
  List.replicate m 0 ++ [2] ++ List.replicate m 1

theorem p878zr_mandatory_len (m : ℕ) : (p878zr_mandatory m).length=2*m+1 := by
  simp [p878zr_mandatory]; omega

-- A closed walk through a stationary step at height m has an ascending
-- subsequence before that step and a descending subsequence afterwards.
theorem p878zr_mandatory_sublist (m : ℕ) (u v : List (Fin 3))
    (hu : p878zr_displacement u = (m:ℤ))
    (hv : p878zr_displacement v = -(m:ℤ)) :
    (p878zr_mandatory m).Sublist (u ++ 2::v) := by
  have h1 : m ≤ u.count (0:Fin 3) := by unfold p878zr_displacement at hu; omega
  have h2 : m ≤ v.count (1:Fin 3) := by unfold p878zr_displacement at hv; omega
  have hs := (List.replicate_sublist_iff).mpr h1
  have ht := (List.replicate_sublist_iff).mpr h2
  simpa [p878zr_mandatory,List.append_assoc] using hs.append (List.Sublist.cons₂ 2 ht)

theorem p878zr_mandatory_count (m n : ℕ) (S : Finset (List (Fin 3)))
    (hS : ∀ w ∈ S, w.length=n ∧ ∃ u v, w=u++2::v ∧
       p878zr_displacement u=(m:ℤ) ∧ p878zr_displacement v=-(m:ℤ)) :
    S.card ≤ n.choose (2*m+1)*3^(n-(2*m+1)) := by
  have hs : S ⊆ (p878zr_superwords n (p878zr_mandatory m)).toFinset := by
    intro w hw
    obtain ⟨hl,u,v,rfl,hu,hv⟩ := hS w hw
    have hh := p878zr_superword_complete (p878zr_mandatory_sublist m u v hu hv)
    rw [hl] at hh
    exact List.mem_toFinset.mpr hh
  calc
    _ ≤ (p878zr_superwords n (p878zr_mandatory m)).toFinset.card := Finset.card_le_card hs
    _ ≤ (p878zr_superwords n (p878zr_mandatory m)).length := List.toFinset_card_le _
    _ = _ := by rw [p878zr_superword_length,p878zr_mandatory_len]

#print axioms p878zr_mandatory_sublist
#print axioms p878zr_mandatory_count
end Lanzarini
