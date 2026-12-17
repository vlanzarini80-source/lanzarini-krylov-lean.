import P87_8zi_Propagation
import P87_8zh_Localized
open scoped BigOperators
namespace Lanzarini
noncomputable section

theorem p878zi_B_prefix_congr {N : ℕ} (b d : Fin N → ℝ) (m : ℕ)
    (h : ∀ i, i.val < m → b i=d i) : p878zb_B b m=p878zb_B d m := by
  unfold p878zb_B
  apply Finset.prod_congr rfl
  intro k hk
  by_cases hn : k < N
  · rw [dif_pos hn,dif_pos hn,h ⟨k,hn⟩ (Finset.mem_range.mp hk)]
  · rw [dif_neg hn,dif_neg hn]

theorem p878zi_error_prefix_congr {N : ℕ} (b d : Fin N → ℝ)
    (A β : ℝ) (εK εQ : ℕ → ℝ) (m : ℕ) (h : ∀ i, i.val < m → b i=d i) :
    p878zi_error b A β εK εQ m=p878zi_error d A β εK εQ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h' : ∀ i : Fin N, i.val < m → b i=d i := fun i hi => h i (by omega)
    rw [p878zi_error,p878zi_error,ih h']
    unfold p878zi_next p878zi_edgeBound p878zi_diagBound p878zi_edgeScale p878zi_diagScale
    rw [p878zi_B_prefix_congr b d (m+1) h,p878zi_B_prefix_congr b d (m+1-1) (fun i hi => h i (by omega))]
    have he : p878zi_refEdge b (m+1)=p878zi_refEdge d (m+1) := by
      unfold p878zi_refEdge
      by_cases hn : m+1-1 < N
      · rw [dif_pos hn,dif_pos hn,h ⟨m+1-1,hn⟩ (by simp)]
      · rw [dif_neg hn,dif_neg hn]
    rw [he]

theorem p878zi_local_prefix_stability {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (εK εQ : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (ha : ∀ i, i.val ≤ m → |a i| ≤ A) (hc : ∀ i, i.val ≤ m → |c i| ≤ A)
    (hb : ∀ i, i.val < m → |b i| ≤ A) (hd : ∀ i, i.val < m → |d i| ≤ A)
    (hbp : ∀ i, i.val < m → β ≤ b i) (hdp : ∀ i, i.val < m → β ≤ d i)
    (hK : ∀ j, 1 ≤ j → j ≤ m → |p878zd_Kcoeff N a b z (2*j)-p878zd_Kcoeff N c d z (2*j)| ≤ εK j)
    (hQ : ∀ j, 1 ≤ j → j ≤ m → |p878za_scalarTaylorCoefficient N a b z (2*j)-
      p878za_scalarTaylorCoefficient N c d z (2*j)| ≤ εQ j) :
    (∀ i, i.val ≤ m → |a i-c i| ≤ p878zi_error b A β εK εQ m) ∧
    (∀ i, i.val+1 ≤ m → |b i-d i| ≤ p878zi_error b A β εK εQ m) := by
  let a' := p878zh_clipA a m
  let c' := p878zh_clipA c m
  let b' := p878zh_clipB b m
  let d' := p878zh_clipB d m
  have ha' (i : Fin N) : |a' i| ≤ A := by
    by_cases h : i.val ≤ m <;> simp [a',p878zh_clipA,h,ha,show 0 ≤ A by linarith]
  have hc' (i : Fin N) : |c' i| ≤ A := by
    by_cases h : i.val ≤ m <;> simp [c',p878zh_clipA,h,hc,show 0 ≤ A by linarith]
  have hb' (i : Fin N) : |b' i| ≤ A := by
    by_cases h : i.val < m <;> simp [b',p878zh_clipB,h,hb,show 0 ≤ A by linarith]
  have hd' (i : Fin N) : |d' i| ≤ A := by
    by_cases h : i.val < m <;> simp [d',p878zh_clipB,h,hd,show 0 ≤ A by linarith]
  have hK' (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      |p878zd_Kcoeff N a' b' z (2*j)-p878zd_Kcoeff N c' d' z (2*j)| ≤ εK j := by
    rw [←(p878zh_clip_coefficients a b z hz m (2*j) (by omega)).1,
      ←(p878zh_clip_coefficients c d z hz m (2*j) (by omega)).1]
    exact hK j hj hjm
  have hQ' (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      |p878za_scalarTaylorCoefficient N a' b' z (2*j)-p878za_scalarTaylorCoefficient N c' d' z (2*j)| ≤ εQ j := by
    rw [←(p878zh_clip_coefficients a b z hz m (2*j) (by omega)).2,
      ←(p878zh_clip_coefficients c d z hz m (2*j) (by omega)).2]
    exact hQ j hj hjm
  obtain ⟨ea,eb⟩ := p878zi_finite_prefix_stability a' c' b' d' z hz
    (by simp [a',p878zh_clipA,hz,h0a]) (by simp [c',p878zh_clipA,hz,h0c]) A β hA hβ
    ha' hc' hb' hd' εK εQ m hmN
    (fun i hi => by simpa [b',p878zh_clipB,hi] using hbp i hi)
    (fun i hi => by simpa [d',p878zh_clipB,hi] using hdp i hi) hK' hQ'
  have hErr : p878zi_error b' A β εK εQ m=p878zi_error b A β εK εQ m :=
    p878zi_error_prefix_congr b' b A β εK εQ m (fun i hi => by simp [b',p878zh_clipB,hi])
  rw [hErr] at ea eb
  constructor
  · intro i hi; simpa [a',c',p878zh_clipA,hi] using ea i hi
  · intro i hi
    have hh : i.val < m := by omega
    simpa [b',d',p878zh_clipB,hh] using eb i hi

#print axioms p878zi_B_prefix_congr
#print axioms p878zi_error_prefix_congr
#print axioms p878zi_local_prefix_stability
end
end Lanzarini
