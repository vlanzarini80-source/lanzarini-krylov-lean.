import P87_8zl_Sufficiency
namespace Lanzarini
noncomputable section
open Filter
open scoped Topology BigOperators

-- Locality for two physical semi-infinite chains with a common prefix.
theorem p878zl_prefix_local (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m r : ℕ) (hdiag : ∀ n, n < m → a n=c n) (hedge : ∀ n, n ≤ m → b n=d n)
    (hr : r < 2*m) :
    p878zl_dataK a b c d r=0 ∧ p878zl_dataQ a b c d r=0 := by
  let M := r+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a' : Fin M → ℝ := fun i => a i.val
  let c' : Fin M → ℝ := fun i => c i.val
  let b' := p878_finB M b
  let d' := p878_finB M d
  obtain ⟨hk,hq⟩ := p878zl_cut A β hA hβ a b ha M z rfl r (by dsimp [M]; omega)
  obtain ⟨hk',hq'⟩ := p878zl_cut A β hA hβ c d hc M z rfl r (by dsimp [M]; omega)
  have h1 (i : Fin M) (hi : i.val < m) : a' i=c' i := hdiag i.val hi
  have h2 (i : Fin M) (hi : i.val < m) : b' i=d' i := hedge (i.val+1) (by omega)
  unfold p878zl_dataK p878zl_dataQ
  rw [hk,hk',hq,hq']
  constructor
  · exact sub_eq_zero.mpr (p878zd_K_below a' c' b' d' m r h1 (fun i hi => h2 i (by omega)) z rfl hr)
  · have hq1 := p878za_physical_scalar_coefficient_tail M a' c' b' m r h1 z rfl hr
    have hq2 := p878zd_Q_edge_local c' b' d' m r h2 z rfl hr.le
    exact sub_eq_zero.mpr (hq1.trans hq2)

theorem p878zl_data_tail (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (hdiag : ∀ n, n < m → a n=c n) (hedge : ∀ n, n ≤ m → b n=d n) :
    p878zl_dataDist R a b c d ≤ ∑' k : ℕ, p878zl_majorant A R (k+2*m) := by
  have hs := p878zl_data_summable A β R hA hβ hR a b c d ha hc
  have hz : ∑ r ∈ Finset.range (2*m), p878zl_dataTerm R a b c d r=0 := by
    apply Finset.sum_eq_zero
    intro r hr
    obtain ⟨hk,hq⟩ := p878zl_prefix_local A β hA hβ a b c d ha hc m r hdiag hedge (Finset.mem_range.mp hr)
    simp [p878zl_dataTerm,hk,hq]
  have he := hs.sum_add_tsum_nat_add (2*m)
  rw [hz,zero_add] at he
  unfold p878zl_dataDist
  rw [←he]
  exact ((summable_nat_add_iff (2*m)).2 hs).tsum_le_tsum
    (fun k => p878zl_term_bound A β R hA hβ hR a b c d ha hc (k+2*m))
    ((summable_nat_add_iff (2*m)).2 (p878zl_majorant_summable A R))

theorem p878zl_majorant_tail_tendsto (A R : ℝ) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, p878zl_majorant A R (k+n)) atTop (𝓝 0) := by
  have hs := p878zl_majorant_summable A R
  have hconst : Tendsto (fun _ : ℕ => ∑' k : ℕ, p878zl_majorant A R k) atTop (𝓝 (∑' k : ℕ, p878zl_majorant A R k)) := tendsto_const_nhds
  have h := hconst.sub hs.hasSum.tendsto_sum_nat
  convert h using 1
  · funext n
    linarith [hs.sum_add_tsum_nat_add n]
  · simp

theorem p878zl_tail_small (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m, N ≤ m → (∑' k : ℕ, p878zl_majorant A R (k+2*m)) < δ := by
  have hh := (Metric.tendsto_nhds.mp (p878zl_majorant_tail_tendsto A R)) δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  refine ⟨N,?_⟩
  intro m hm
  have h := hN (2*m) (by omega)
  rw [Real.dist_eq,sub_zero] at h
  have h0 : 0 ≤ ∑' k : ℕ, p878zl_majorant A R (k+2*m) :=
    tsum_nonneg (fun _ => by unfold p878zl_majorant; positivity)
  rwa [abs_of_nonneg h0] at h

def p878zl_baseEdge (β : ℝ) : ℕ → ℝ := fun _ => β
def p878zl_bumpEdge (A β : ℝ) (m : ℕ) : ℕ → ℝ := fun n => if n=m+1 then A else β

theorem p878zl_flat_admissible (A β : ℝ) (hA : 1 ≤ A) (hβA : β ≤ A) :
    p878zl_admissible A β p878zk_flat (p878zl_baseEdge β) := by
  exact ⟨rfl,fun _ => by simp [p878zk_flat,show 0 ≤ A by linarith],fun _ => ⟨le_rfl,hβA⟩⟩

theorem p878zl_diag_admissible (A β : ℝ) (hA : 1 ≤ A) (hβA : β ≤ A) (m : ℕ) (hm : 1 ≤ m) :
    p878zl_admissible A β (p878zk_bump m) (p878zl_baseEdge β) :=
  ⟨p878zk_bump_gauge m hm,fun n => (p878zk_bump_bound m n).trans hA,fun _ => ⟨le_rfl,hβA⟩⟩

theorem p878zl_edge_admissible (A β : ℝ) (hA : 1 ≤ A) (hβA : β ≤ A) (m : ℕ) :
    p878zl_admissible A β p878zk_flat (p878zl_bumpEdge A β m) := by
  refine ⟨rfl,fun _ => by simp [p878zk_flat,show 0 ≤ A by linarith],?_⟩
  intro n
  by_cases h : n=m+1 <;> simp [p878zl_bumpEdge,h,hβA]

theorem p878zl_diag_tail (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (m : ℕ) (hm : 1 ≤ m) :
    p878zl_dataDist R (p878zk_bump m) (p878zl_baseEdge β) p878zk_flat (p878zl_baseEdge β) ≤
      ∑' k : ℕ, p878zl_majorant A R (k+2*m) :=
  p878zl_data_tail A β R hA hβ hR _ _ _ _
    (p878zl_diag_admissible A β hA hβA m hm) (p878zl_flat_admissible A β hA hβA) m
    (fun n hn => by simp [p878zk_bump,p878zk_flat,show n ≠ m by omega]) (fun _ _ => rfl)

theorem p878zl_edge_tail (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (m : ℕ) :
    p878zl_dataDist R p878zk_flat (p878zl_bumpEdge A β m) p878zk_flat (p878zl_baseEdge β) ≤
      ∑' k : ℕ, p878zl_majorant A R (k+2*m) :=
  p878zl_data_tail A β R hA hβ hR _ _ _ _
    (p878zl_edge_admissible A β hA hβA m) (p878zl_flat_admissible A β hA hβA) m
    (fun _ _ => rfl) (fun n hn => by simp [p878zl_bumpEdge,p878zl_baseEdge,show n ≠ m+1 by omega])

-- A strictly weaker hypothesis than uniform continuity on the entire
-- class: continuity of the inverse at the constant chain (0,β).
def p878zl_local_inverse (A β R : ℝ) (w v : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a b : ℕ → ℝ, p878zl_admissible A β a b →
      p878zl_dataDist R a b p878zk_flat (p878zl_baseEdge β) < δ →
      p878zl_paramDist w v a b p878zk_flat (p878zl_baseEdge β) < ε

theorem p878zl_uniform_implies_local (A β R : ℝ) (hA : 1 ≤ A) (hβA : β ≤ A)
    (w v : ℕ → ℝ) (h : p878zl_uniform_inverse A β R w v) :
    p878zl_local_inverse A β R w v := by
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := h ε hε
  exact ⟨δ,hδ,fun a b ha hdata => hh a b _ _ ha (p878zl_flat_admissible A β hA hβA) hdata⟩

theorem p878zl_diag_decay_necessary (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) (h : p878zl_local_inverse A β R w v) :
    p878zl_decay w := by
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := h ε hε
  obtain ⟨N,hN⟩ := p878zl_tail_small A R hA hR.le δ hδ
  refine ⟨N+1,?_⟩
  intro m hm
  have hm1 : 1 ≤ m := by omega
  have ha := p878zl_diag_admissible A β hA hβA m hm1
  have hc := p878zl_flat_admissible A β hA hβA
  have hd := (p878zl_diag_tail A β R hA hβ hβA hR.le m hm1).trans_lt (hN m (by omega))
  have hi := hh _ _ ha hd
  have hs := (p878zl_param_le_iff A β W hA hβ w v _ _ _ _ hw ha hc _).mp le_rfl
  have hcell := (hs.1 m).trans_lt hi
  simpa [p878zk_bump,p878zk_flat] using hcell

theorem p878zl_edge_decay_necessary (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β < A) (hR : 0 < R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) (h : p878zl_local_inverse A β R w v) :
    p878zl_decay v := by
  intro ε hε
  have hp : 0 < A-β := sub_pos.mpr hβA
  obtain ⟨δ,hδ,hh⟩ := h (ε*(A-β)) (mul_pos hε hp)
  obtain ⟨N,hN⟩ := p878zl_tail_small A R hA hR.le δ hδ
  refine ⟨N,?_⟩
  intro m hm
  have ha := p878zl_edge_admissible A β hA hβA.le m
  have hc := p878zl_flat_admissible A β hA hβA.le
  have hd := (p878zl_edge_tail A β R hA hβ hβA.le hR.le m).trans_lt (hN m hm)
  have hi := hh _ _ ha hd
  have hs := (p878zl_param_le_iff A β W hA hβ w v _ _ _ _ hw ha hc _).mp le_rfl
  have hcell := (hs.2 m).trans_lt hi
  simp only [p878zl_bumpEdge,ite_true,p878zl_baseEdge,abs_of_pos hp] at hcell
  exact lt_of_mul_lt_mul_right hcell hp.le

theorem p878zl_local_classification (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) :
    p878zl_local_inverse A β R w v ↔ p878zl_decay w ∧ (β=A ∨ p878zl_decay v) := by
  constructor
  · intro h
    refine ⟨p878zl_diag_decay_necessary A β R W hA hβ hβA hR w v hw h,?_⟩
    rcases lt_or_eq_of_le hβA with hlt | he
    · exact Or.inr (p878zl_edge_decay_necessary A β R W hA hβ hlt hR w v hw h)
    · exact Or.inl he
  · rintro ⟨hd,he⟩
    exact p878zl_uniform_implies_local A β R hA hβA w v (p878zl_decay_sufficient A β R W hA hβ hR w v hw hd he)

theorem p878zl_uniform_classification (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) :
    p878zl_uniform_inverse A β R w v ↔
      Tendsto w atTop (𝓝 0) ∧ (β=A ∨ Tendsto v atTop (𝓝 0)) := by
  rw [←p878zl_decay_iff_tendsto w (fun n => (hw.2.1 n).1.le),←p878zl_decay_iff_tendsto v (fun n => (hw.2.2 n).1.le)]
  constructor
  · intro h
    exact (p878zl_local_classification A β R W hA hβ hβA hR w v hw).mp
      (p878zl_uniform_implies_local A β R hA hβA w v h)
  · rintro ⟨hd,he⟩
    exact p878zl_decay_sufficient A β R W hA hβ hR w v hw hd he

#print axioms p878zl_prefix_local
#print axioms p878zl_data_tail
#print axioms p878zl_majorant_tail_tendsto
#print axioms p878zl_tail_small
#print axioms p878zl_flat_admissible
#print axioms p878zl_diag_admissible
#print axioms p878zl_edge_admissible
#print axioms p878zl_diag_tail
#print axioms p878zl_edge_tail
#print axioms p878zl_uniform_implies_local
#print axioms p878zl_diag_decay_necessary
#print axioms p878zl_edge_decay_necessary
#print axioms p878zl_local_classification
#print axioms p878zl_uniform_classification
end
end Lanzarini
