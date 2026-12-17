import P87_8zh_Propagation
namespace Lanzarini
noncomputable section

-- Erase all coordinates outside the observed prefix. The certified
-- locality identities guarantee exact preservation of both Taylor channels.
def p878zh_clipA {N : ℕ} (a : Fin N → ℝ) (m : ℕ) : Fin N → ℝ :=
  fun i => if i.val ≤ m then a i else 0

def p878zh_clipB {N : ℕ} (b : Fin N → ℝ) (m : ℕ) : Fin N → ℝ :=
  fun i => if i.val < m then b i else 0

theorem p878zh_clip_coefficients {N : ℕ} (a b : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (m r : ℕ) (hr : r ≤ 2*m) :
    p878zd_Kcoeff N a b z r =
      p878zd_Kcoeff N (p878zh_clipA a m) (p878zh_clipB b m) z r ∧
    p878za_scalarTaylorCoefficient N a b z r =
      p878za_scalarTaylorCoefficient N (p878zh_clipA a m) (p878zh_clipB b m) z r := by
  constructor
  · apply p878zd_K_below a (p878zh_clipA a m) b (p878zh_clipB b m) (m+1) r _ _ z hz (by omega)
    · intro i hi; simp [p878zh_clipA,show i.val ≤ m by omega]
    · intro i hi; simp [p878zh_clipB,show i.val < m by omega]
  · calc
      _ = p878za_scalarTaylorCoefficient N (p878zh_clipA a m) b z r :=
        p878za_physical_scalar_coefficient_tail N a (p878zh_clipA a m) b (m+1) r
          (by intro i hi; simp [p878zh_clipA,show i.val ≤ m by omega]) z hz (by omega)
      _ = _ := p878zd_Q_edge_local (p878zh_clipA a m) b (p878zh_clipB b m) m r
          (by intro i hi; simp [p878zh_clipB,hi]) z hz hr

theorem p878zh_local_prefix_stability {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (εK εQ : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (ha : ∀ i, i.val ≤ m → |a i| ≤ A) (hc : ∀ i, i.val ≤ m → |c i| ≤ A)
    (hb : ∀ i, i.val < m → |b i| ≤ A) (hd : ∀ i, i.val < m → |d i| ≤ A)
    (hbp : ∀ i, i.val < m → β ≤ b i) (hdp : ∀ i, i.val < m → β ≤ d i)
    (hK : ∀ j, 1 ≤ j → j ≤ m → |p878zd_Kcoeff N a b z (2*j)-p878zd_Kcoeff N c d z (2*j)| ≤ εK j)
    (hQ : ∀ j, 1 ≤ j → j ≤ m → |p878za_scalarTaylorCoefficient N a b z (2*j)-
      p878za_scalarTaylorCoefficient N c d z (2*j)| ≤ εQ j) :
    (∀ i, i.val ≤ m → |a i-c i| ≤ p878zh_error N A β εK εQ m) ∧
    (∀ i, i.val+1 ≤ m → |b i-d i| ≤ p878zh_error N A β εK εQ m) := by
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
  obtain ⟨ea,eb⟩ := p878zh_finite_prefix_stability a' c' b' d' z hz
    (by simp [a',p878zh_clipA,hz,h0a]) (by simp [c',p878zh_clipA,hz,h0c]) A β hA hβ
    ha' hc' hb' hd' εK εQ m hmN
    (fun i hi => by simpa [b',p878zh_clipB,hi] using hbp i hi)
    (fun i hi => by simpa [d',p878zh_clipB,hi] using hdp i hi) hK' hQ'
  constructor
  · intro i hi; simpa [a',c',p878zh_clipA,hi] using ea i hi
  · intro i hi
    have hh : i.val < m := by omega
    simpa [b',d',p878zh_clipB,hh] using eb i hi

#print axioms p878zh_clip_coefficients
#print axioms p878zh_local_prefix_stability
end
end Lanzarini
