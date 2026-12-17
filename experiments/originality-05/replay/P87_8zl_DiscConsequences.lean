import P87_8zl_Disc
import P87_8zl_Consequences
namespace Lanzarini
noncomputable section
open scoped Topology
open Filter

def p878zl_local_inverse_disc (A β R : ℝ) (w v : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a b : ℕ → ℝ, p878zl_admissible A β a b →
      p878zl_discDist R a b p878zk_flat (p878zl_baseEdge β) < δ →
      p878zl_paramDist w v a b p878zk_flat (p878zl_baseEdge β) < ε

theorem p878zl_disc_local_classification (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) :
    p878zl_local_inverse_disc A β R w v ↔ p878zl_decay w ∧ (β=A ∨ p878zl_decay v) := by
  constructor
  · intro h
    apply (p878zl_local_classification A β R W hA hβ hβA hR w v hw).mp
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := h ε hε
    refine ⟨δ,hδ,?_⟩
    intro a b ha hd
    exact hh a b ha ((p878zl_disc_le_data A β R hA hβ hR.le a b _ _ ha
      (p878zl_flat_admissible A β hA hβA)).trans_lt hd)
  · intro h
    have hv : β=A ∨ Tendsto v atTop (𝓝 0) := by
      rcases h.2 with he | hv
      · exact Or.inl he
      · exact Or.inr ((p878zl_decay_iff_tendsto v (fun n => (hw.2.2 n).1.le)).mp hv)
    have hu := (p878zl_disc_classification A β R W hA hβ hβA hR w v hw).mpr
      ⟨(p878zl_decay_iff_tendsto w (fun n => (hw.2.1 n).1.le)).mp h.1,hv⟩
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := hu ε hε
    exact ⟨δ,hδ,fun a b ha hd => hh a b _ _ ha (p878zl_flat_admissible A β hA hβA) hd⟩

theorem p878zl_disc_modulus_bound (A β R W ε : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R) (hε : 0 < ε)
    (w v a b c d : ℕ → ℝ) (hw : p878zl_weights W w v)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (m : ℕ)
    (htA : ∀ n, m<n → w n ≤ ε/(4*A))
    (htB : β=A ∨ ∀ n, m<n → v n ≤ ε/(4*A))
    (hdata : p878zl_discDist R a b c d < p878zl_modulus A β (R/2) W ε m/4) :
    p878zl_paramDist w v a b c d < ε := by
  apply p878zl_modulus_bound A β (R/2) W ε hA hβ (by positivity) hε w v a b c d hw ha hc m htA htB
  have hh := p878zl_data_half_le_disc A β R hA hβ hR a b c d ha hc
  linarith

#print axioms p878zl_disc_local_classification
#print axioms p878zl_disc_modulus_bound
end
end Lanzarini
