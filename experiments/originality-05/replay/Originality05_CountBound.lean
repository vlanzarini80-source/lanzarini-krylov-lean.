import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
namespace Lanzarini.Originality05

-- A finite family injected into k-element sets of n positions has at most choose n k elements.
-- This is the counting target of the first-hit reflection; the encoding must be constructed separately.
theorem card_le_choose_of_encoding {α : Type*} [DecidableEq α] (n k : ℕ)
    (s : Finset α) (encode : α → Finset (Fin n))
    (hinj : Set.InjOn encode ↑s) (hcard : ∀ a ∈ s, (encode a).card = k) :
    s.card ≤ n.choose k := by
  have sub : s.image encode ⊆ (Finset.univ : Finset (Fin n)).powersetCard k := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hcard a ha⟩
  calc
    s.card = (s.image encode).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card := Finset.card_le_card sub
    _ = n.choose k := by simp

#print axioms card_le_choose_of_encoding
end Lanzarini.Originality05
