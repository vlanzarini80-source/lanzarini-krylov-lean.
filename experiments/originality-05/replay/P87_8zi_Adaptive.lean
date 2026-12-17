import P87_8zh_Exact
namespace Lanzarini
noncomputable section

-- One-sided, computable from a reference chain and a lower bound for
-- the compared edge. No exact agreement of reconstructed prefixes is assumed
-- in the subsequent propagation theorem (hybrid argument).
def p878zi_refEdge {N : ℕ} (b : Fin N → ℝ) (m : ℕ) : ℝ :=
  if h : m-1 < N then b ⟨m-1,h⟩ else 0

def p878zi_edgeScale {N : ℕ} (b : Fin N → ℝ) (β : ℝ) (m : ℕ) : ℝ :=
  (m:ℝ)*(p878zb_B b (m-1))^2*(p878zi_refEdge b m+β)/p878zg_D m

def p878zi_diagScale {N : ℕ} (b : Fin N → ℝ) (m : ℕ) : ℝ :=
  (p878zb_B b m)^2/(2*p878zg_D m)

theorem p878zi_edgeScale_ge {N : ℕ} (b : Fin N → ℝ) (β : ℝ) (hβ : 0 < β)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N) (hb : ∀ i, i.val < m → β ≤ b i) :
    p878zg_edgeScale β m ≤ p878zi_edgeScale b β m := by
  let i : Fin N := ⟨m-1,by omega⟩
  have hi : i.val < m := by dsimp [i]; omega
  have hP := p878zh_prefix_product_lower b β hβ.le (m-1) (by omega) (fun j hj => hb j (by omega))
  have hP0 : 0 ≤ p878zb_B b (m-1) := (by positivity : 0 ≤ β^(m-1)).trans hP
  have hbi := hb i hi
  unfold p878zg_edgeScale p878zi_edgeScale p878zi_refEdge
  rw [dif_pos (show m-1 < N by omega)]
  apply div_le_div_of_nonneg_right _ (p878zg_D_pos m hm).le
  gcongr
  change 2*β ≤ b i+β
  linarith

theorem p878zi_diagScale_ge {N : ℕ} (b : Fin N → ℝ) (β : ℝ) (hβ : 0 < β)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N) (hb : ∀ i, i.val < m → β ≤ b i) :
    p878zg_diagScale β m ≤ p878zi_diagScale b m := by
  have hP := p878zh_prefix_product_lower b β hβ.le m hmN hb
  unfold p878zg_diagScale p878zi_diagScale
  apply div_le_div_of_nonneg_right _ (by have := p878zg_D_pos m hm; positivity)
  gcongr

theorem p878zi_edgeScale_pos {N : ℕ} (b : Fin N → ℝ) (β : ℝ) (hβ : 0 < β)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N) (hb : ∀ i, i.val < m → β ≤ b i) :
    0 < p878zi_edgeScale b β m :=
  (p878zg_edgeScale_pos β hβ m hm).trans_le (p878zi_edgeScale_ge b β hβ m hm hmN hb)

theorem p878zi_diagScale_pos {N : ℕ} (b : Fin N → ℝ) (β : ℝ) (hβ : 0 < β)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N) (hb : ∀ i, i.val < m → β ≤ b i) :
    0 < p878zi_diagScale b m :=
  (p878zg_diagScale_pos β hβ m hm).trans_le (p878zi_diagScale_ge b β hβ m hm hmN hb)

theorem p878zi_edge_adaptive_bound {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (β : ℝ) (hβ : 0 < β)
    (hbp : ∀ i, i.val < m → β ≤ b i) (hdp : ∀ i, i.val < m → β ≤ d i)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i) :
    p878zi_edgeScale b β m*|b ⟨m-1,by omega⟩-d ⟨m-1,by omega⟩| ≤
      |p878zd_Kcoeff N a b z (2*m)-p878zd_Kcoeff N c d z (2*m)| := by
  let i : Fin N := ⟨m-1,by omega⟩
  have hi : i.val < m := by dsimp [i]; omega
  have hx := hbp i hi
  have hy := hdp i hi
  rw [←p878zh_edge_exact a c b d z hz h0a h0c m hm hmN (hβ.le.trans hx) (hβ.le.trans hy) ha hb]
  unfold p878zi_edgeScale p878zi_refEdge
  rw [dif_pos (show m-1 < N by omega)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply div_le_div_of_nonneg_right _ (p878zg_D_pos m hm).le
  gcongr

theorem p878zi_diag_adaptive_exact {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val < m → b i=d i) :
    p878zi_diagScale b m*|a ⟨m,hmN⟩-c ⟨m,hmN⟩| =
      |p878za_scalarTaylorCoefficient N a b z (2*m)-p878za_scalarTaylorCoefficient N c d z (2*m)| :=
  p878zh_diag_exact a c b d z hz h0a h0c m hm hmN ha hb

#print axioms p878zi_edgeScale_ge
#print axioms p878zi_diagScale_ge
#print axioms p878zi_edgeScale_pos
#print axioms p878zi_diagScale_pos
#print axioms p878zi_edge_adaptive_bound
#print axioms p878zi_diag_adaptive_exact
end
end Lanzarini
