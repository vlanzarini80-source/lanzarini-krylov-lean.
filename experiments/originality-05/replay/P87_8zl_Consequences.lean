import P87_8zl_Necessity
namespace Lanzarini
noncomputable section
open scoped Topology BigOperators

-- No dependence on the unphysical b(0), and no ambiguity beyond
-- the already fixed a(0)=0 gauge.
theorem p878zl_data_zero_iff (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    p878zl_dataDist R a b c d=0 ↔ a=c ∧ ∀ n, b (n+1)=d (n+1) := by
  constructor
  · intro h
    constructor
    · funext n
      apply sub_eq_zero.mp
      apply abs_eq_zero.mp
      have hh := (p878zl_prefix_bound A β R hA hβ hR a b c d ha hc n).1 n le_rfl
      rw [h,zero_mul] at hh
      exact le_antisymm hh (abs_nonneg _)
    · intro n
      apply sub_eq_zero.mp
      apply abs_eq_zero.mp
      have hh := (p878zl_prefix_bound A β R hA hβ hR a b c d ha hc n).2 n le_rfl
      rw [h,zero_mul] at hh
      exact le_antisymm hh (abs_nonneg _)
  · rintro ⟨rfl,h⟩
    unfold p878zl_dataDist
    have hh (r : ℕ) : p878zl_dataTerm R a b a d r=0 := by
      let M := r+2
      let z : Fin M := ⟨0,by dsimp [M]; omega⟩
      obtain ⟨hk,hq⟩ := p878zl_cut A β hA hβ a b ha M z rfl r (by dsimp [M]; omega)
      obtain ⟨hk',hq'⟩ := p878zl_cut A β hA hβ a d hc M z rfl r (by dsimp [M]; omega)
      have he : p878_finB M b=p878_finB M d := by
        funext i; exact h i.val
      simp only [p878zl_dataTerm,p878zl_dataK,p878zl_dataQ,hk,hk',hq,hq',he,sub_self,abs_zero,add_zero,zero_mul]
    simp [hh]

theorem p878zl_diag_modulus_lower (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) (m : ℕ) (hm : 1 ≤ m) :
    p878zl_dataDist R (p878zk_bump m) (p878zl_baseEdge β) p878zk_flat (p878zl_baseEdge β) ≤
      (∑' k : ℕ, p878zl_majorant A R (k+2*m)) ∧
    w m ≤ p878zl_paramDist w v (p878zk_bump m) (p878zl_baseEdge β) p878zk_flat (p878zl_baseEdge β) := by
  refine ⟨p878zl_diag_tail A β R hA hβ hβA hR m hm,?_⟩
  have hh := (p878zl_param_le_iff A β W hA hβ w v _ _ _ _ hw
    (p878zl_diag_admissible A β hA hβA m hm) (p878zl_flat_admissible A β hA hβA) _).mp le_rfl
  simpa [p878zk_bump,p878zk_flat] using hh.1 m

theorem p878zl_edge_modulus_lower (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) (m : ℕ) :
    p878zl_dataDist R p878zk_flat (p878zl_bumpEdge A β m) p878zk_flat (p878zl_baseEdge β) ≤
      (∑' k : ℕ, p878zl_majorant A R (k+2*m)) ∧
    v m*(A-β) ≤ p878zl_paramDist w v p878zk_flat (p878zl_bumpEdge A β m) p878zk_flat (p878zl_baseEdge β) := by
  refine ⟨p878zl_edge_tail A β R hA hβ hβA hR m,?_⟩
  have hh := (p878zl_param_le_iff A β W hA hβ w v _ _ _ _ hw
    (p878zl_edge_admissible A β hA hβA m) (p878zl_flat_admissible A β hA hβA) _).mp le_rfl
  simpa [p878zl_bumpEdge,p878zl_baseEdge,abs_of_nonneg (sub_nonneg.mpr hβA)] using hh.2 m

#print axioms p878zl_data_zero_iff
#print axioms p878zl_diag_modulus_lower
#print axioms p878zl_edge_modulus_lower
end
end Lanzarini
