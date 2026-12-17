import P87_8zo_Influence
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem p878zo_even_prefix_local (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (hdiag : ∀ n, n ≤ m → a n=c n) (hedge : ∀ n, n ≤ m → b n=d n) :
    p878zl_dataK a b c d (2*m)=0 ∧ p878zl_dataQ a b c d (2*m)=0 := by
  let M := 2*m+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let aa : Fin M → ℝ := fun i => a i.val
  let cc : Fin M → ℝ := fun i => c i.val
  let bb := p878_finB M b
  let dd := p878_finB M d
  obtain ⟨hk,hq⟩ := p878zl_cut A β hA hβ a b ha M z rfl (2*m) (by dsimp [M]; omega)
  obtain ⟨hk',hq'⟩ := p878zl_cut A β hA hβ c d hc M z rfl (2*m) (by dsimp [M]; omega)
  unfold p878zl_dataK p878zl_dataQ
  rw [hk,hk',hq,hq']
  constructor
  · exact sub_eq_zero.mpr (p878zd_K_below aa cc bb dd (m+1) (2*m)
      (fun i hi => hdiag i.val (by omega)) (fun i hi => hedge (i.val+1) (by omega)) z rfl (by omega))
  · exact sub_eq_zero.mpr ((p878za_physical_scalar_coefficient_tail M aa cc bb (m+1) (2*m)
      (fun i hi => hdiag i.val (by omega)) z rfl (by omega)).trans
      (p878zd_Q_edge_local cc bb dd m (2*m) (fun i hi => hedge (i.val+1) (by omega)) z rfl le_rfl))

theorem p878zo_even_inc_zero (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (j m : ℕ) (hmj : m < j) :
    p878zo_incK a b c d j (2*m)=0 ∧ p878zo_incQ a b c d j (2*m)=0 := by
  apply p878zo_even_prefix_local A β hA hβ _ _ _ _
    (p878zo_hybrid_admissible A β a b c d ha hc _ _)
    (p878zo_hybrid_admissible A β a b c d ha hc _ _) m
  · intro n hn
    simp [p878zo_hybrid,show n < j+1 by omega,show n < j by omega]
  · intro n hn
    simp [p878zo_hybrid,show n < j+1 by omega,show n < j by omega]

theorem p878zo_even_telescope (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) :
    p878zl_dataK a b c d (2*m)=∑ j ∈ Finset.range (m+1), p878zo_incK a b c d j (2*m) ∧
    p878zl_dataQ a b c d (2*m)=∑ j ∈ Finset.range (m+1), p878zo_incQ a b c d j (2*m) := by
  obtain ⟨hk,hq⟩ := p878zo_exact_prefix A β hA hβ a b c d ha hc m
  obtain ⟨hk0,hq0⟩ := p878zo_even_inc_zero A β hA hβ a b c d ha hc (m+1) m (by omega)
  rw [Finset.sum_range_succ,hk0,add_zero] at hk
  rw [Finset.sum_range_succ,hq0,add_zero] at hq
  exact ⟨hk,hq⟩

-- Split the last block into its incoming edge and diagonal.
def p878zo_edgeQ (a b c d : ℕ → ℝ) (j r : ℕ) : ℝ :=
  p878zl_dataQ (p878zo_hybrid a c j) (p878zo_hybrid b d (j+1))
    (p878zo_hybrid a c j) (p878zo_hybrid b d j) r
def p878zo_diagQ (a b c d : ℕ → ℝ) (j r : ℕ) : ℝ :=
  p878zl_dataQ (p878zo_hybrid a c (j+1)) (p878zo_hybrid b d (j+1))
    (p878zo_hybrid a c j) (p878zo_hybrid b d (j+1)) r

theorem p878zo_splitQ (a b c d : ℕ → ℝ) (j r : ℕ) :
    p878zo_incQ a b c d j r = p878zo_diagQ a b c d j r+p878zo_edgeQ a b c d j r := by
  unfold p878zo_incQ p878zo_diagQ p878zo_edgeQ p878zl_dataQ
  ring

theorem p878zo_top_edge (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (hm : 1 ≤ m) :
    p878zg_edgeScale β m*|b m-d m| ≤ |p878zo_incK a b c d m (2*m)| := by
  let M := 2*m+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a' := p878zo_hybrid a c (m+1)
  let c' := p878zo_hybrid a c m
  let b' := p878zo_hybrid b d (m+1)
  let d' := p878zo_hybrid b d m
  have ha' := p878zo_hybrid_admissible A β a b c d ha hc (m+1) (m+1)
  have hc' := p878zo_hybrid_admissible A β a b c d ha hc m m
  obtain ⟨hk,hq⟩ := p878zl_cut A β hA hβ a' b' ha' M z rfl (2*m) (by dsimp [M]; omega)
  obtain ⟨hk',hq'⟩ := p878zl_cut A β hA hβ c' d' hc' M z rfl (2*m) (by dsimp [M]; omega)
  have hh := p878zh_edge_prefix_bound (fun i : Fin M => a' i.val) (fun i : Fin M => c' i.val)
    (p878_finB M b') (p878_finB M d') z rfl ha'.1 hc'.1 m hm (by dsimp [M]; omega) β hβ
    (fun i _ => (ha'.2.2 (i.val+1)).1) (fun i _ => (hc'.2.2 (i.val+1)).1)
    (fun i hi => by simp [a',c',p878zo_hybrid,hi,show i.val < m+1 by omega])
    (fun i hi => by simp [p878_finB,b',d',p878zo_hybrid,hi,show i.val+1 < m+1 by omega])
  unfold p878zo_incK p878zl_dataK
  change _ ≤ |p878ze_KCoeff a' b' (2*m)-p878ze_KCoeff c' d' (2*m)|
  rw [hk,hk']
  simpa [p878_finB,b',d',p878zo_hybrid,show m-1+1=m by omega] using hh

theorem p878zo_top_diag (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (hm : 1 ≤ m) :
    p878zg_diagScale β m*|a m-c m| ≤ |p878zo_diagQ a b c d m (2*m)| := by
  let M := 2*m+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a' := p878zo_hybrid a c (m+1)
  let c' := p878zo_hybrid a c m
  let b' := p878zo_hybrid b d (m+1)
  have ha' := p878zo_hybrid_admissible A β a b c d ha hc (m+1) (m+1)
  have hc' := p878zo_hybrid_admissible A β a b c d ha hc m (m+1)
  obtain ⟨hk,hq⟩ := p878zl_cut A β hA hβ a' b' ha' M z rfl (2*m) (by dsimp [M]; omega)
  obtain ⟨hk',hq'⟩ := p878zl_cut A β hA hβ c' b' hc' M z rfl (2*m) (by dsimp [M]; omega)
  have hh := p878zi_diag_adaptive_exact (fun i : Fin M => a' i.val) (fun i : Fin M => c' i.val)
    (p878_finB M b') (p878_finB M b') z rfl ha'.1 hc'.1 m hm (by dsimp [M]; omega)
    (fun i hi => by simp [a',c',p878zo_hybrid,hi,show i.val < m+1 by omega]) (fun i _ => rfl)
  have hs := p878zi_diagScale_ge (p878_finB M b') β hβ m hm (by dsimp [M]; omega)
    (fun i _ => (ha'.2.2 (i.val+1)).1)
  unfold p878zo_diagQ p878zl_dataQ
  change _ ≤ |p878ze_QCoeff a' b' (2*m)-p878ze_QCoeff c' b' (2*m)|
  rw [hq,hq']
  exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by simpa [a',c',p878zo_hybrid] using hh.le)

theorem p878zo_edgeQ_bound (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (j r : ℕ) :
    |p878zo_edgeQ a b c d j r| ≤ p878zi_FQ A r*|b j-d j| := by
  exact (p878zn_semi_lipschitz A β hA hβ _ _ _ _
    (p878zo_hybrid_admissible A β a b c d ha hc j (j+1))
    (p878zo_hybrid_admissible A β a b c d ha hc j j)
    _ (abs_nonneg _) (fun n => by simp [abs_nonneg])
    (fun n => p878zo_hybrid_step_bound b d j n) r).2

end
end Lanzarini
