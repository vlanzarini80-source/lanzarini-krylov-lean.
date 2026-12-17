import P87_8zg_LocalInverse
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem p878zh_edge_exact {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (hbp : 0 ≤ b ⟨m-1,by omega⟩) (hdp : 0 ≤ d ⟨m-1,by omega⟩)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i) :
    ((m:ℝ)*(p878zb_B b (m-1))^2*(b ⟨m-1,by omega⟩+d ⟨m-1,by omega⟩)/p878zg_D m)*|b ⟨m-1,by omega⟩-d ⟨m-1,by omega⟩| =
      |p878zd_Kcoeff N a b z (2*m)-p878zd_Kcoeff N c d z (2*m)| := by
  let i : Fin N := ⟨m-1,by omega⟩
  have hD := p878zg_D_pos m hm
  have hf := p878zd_K_centered_edge_formula a c b d m hm hmN z hz
    (by simpa [h0a,h0c] using ha)
    hb
  rw [sub_div,←p878zd_K_deriv,←p878zd_K_deriv] at hf
  change _ = (m:ℝ)*(p878zb_B b (m-1))^2*(b i^2-d i^2)/p878zg_D m at hf
  rw [hf]
  rw [show b i^2-d i^2=(b i-d i)*(b i+d i) by ring,abs_div,abs_mul,abs_mul,abs_mul]
  have hm' : (0:ℝ) ≤ m := by positivity
  have hsum : 0 ≤ b i+d i := by dsimp [i] at *; linarith
  rw [abs_of_nonneg hm',abs_of_nonneg (sq_nonneg (p878zb_B b (m-1))),abs_of_nonneg hsum,abs_of_pos hD]
  ring

theorem p878zh_diag_exact {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val < m → b i=d i) :
    ((p878zb_B b m)^2/(2*p878zg_D m))*|a ⟨m,hmN⟩-c ⟨m,hmN⟩| =
      |p878za_scalarTaylorCoefficient N a b z (2*m)-p878za_scalarTaylorCoefficient N c d z (2*m)| := by
  let u : Fin N := ⟨m,hmN⟩
  have hD := p878zg_D_pos m hm
  have hden : 0 < 2*p878zg_D m := by positivity
  have hf := p878zd_Q_centered_leading a c b d m hm z u hz rfl
    (by simpa [h0a,h0c] using ha) hb
  have hza : p878zd_Qcenter N a b z=p878zb_Q N a b z := by
    funext t; simp [p878zd_Qcenter,h0a]
  have hzc : p878zd_Qcenter N c d z=p878zb_Q N c d z := by
    funext t; simp [p878zd_Qcenter,h0c]
  rw [hza,hzc,sub_div,←p878zb_Q_deriv,←p878zb_Q_deriv,h0a,h0c,sub_zero,sub_zero] at hf
  have hf' : p878za_scalarTaylorCoefficient N a b z (2*m)-p878za_scalarTaylorCoefficient N c d z (2*m)
      = -((a u-c u)*(p878zb_B b m)^2)/(2*p878zg_D m) := by
    rw [hf]
    unfold p878zg_D
    ring
  rw [hf',abs_div,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg (p878zb_B b m)),abs_of_pos hden]
  ring


theorem p878zh_prefix_product_lower {N : ℕ} (b : Fin N → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (m : ℕ) (hm : m < N) (hb : ∀ i, i.val < m → β ≤ b i) :
    β^m ≤ p878zb_B b m := by
  unfold p878zb_B
  calc
    β^m = ∏ _ ∈ Finset.range m, β := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun _ _ => hβ)
      intro k hk
      have hkm := Finset.mem_range.mp hk
      have hkN : k < N := by omega
      rw [dif_pos hkN]
      exact hb ⟨k,hkN⟩ hkm

theorem p878zh_edge_prefix_bound {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (β : ℝ) (hβ : 0 < β)
    (hbp : ∀ i, i.val < m → β ≤ b i) (hdp : ∀ i, i.val < m → β ≤ d i)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i) :
    p878zg_edgeScale β m*|b ⟨m-1,by omega⟩-d ⟨m-1,by omega⟩| ≤
      |p878zd_Kcoeff N a b z (2*m)-p878zd_Kcoeff N c d z (2*m)| := by
  let i : Fin N := ⟨m-1,by omega⟩
  have hi : i.val < m := by dsimp [i]; omega
  have hx := hbp i hi
  have hy := hdp i hi
  have hP := p878zh_prefix_product_lower b β hβ.le (m-1) (by omega) (fun j hj => hbp j (by omega))
  have hP0 : 0 ≤ p878zb_B b (m-1) := (by positivity : 0 ≤ β^(m-1)).trans hP
  rw [←p878zh_edge_exact a c b d z hz h0a h0c m hm hmN (hβ.le.trans hx) (hβ.le.trans hy) ha hb]
  unfold p878zg_edgeScale
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply div_le_div_of_nonneg_right _ (p878zg_D_pos m hm).le
  gcongr
  linarith

theorem p878zh_diag_prefix_bound {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (β : ℝ) (hβ : 0 < β)
    (hbp : ∀ i, i.val < m → β ≤ b i)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val < m → b i=d i) :
    p878zg_diagScale β m*|a ⟨m,hmN⟩-c ⟨m,hmN⟩| ≤
      |p878za_scalarTaylorCoefficient N a b z (2*m)-p878za_scalarTaylorCoefficient N c d z (2*m)| := by
  have hP := p878zh_prefix_product_lower b β hβ.le m hmN hbp
  rw [←p878zh_diag_exact a c b d z hz h0a h0c m hm hmN ha hb]
  unfold p878zg_diagScale
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply div_le_div_of_nonneg_right _ (by have := p878zg_D_pos m hm; positivity)
  gcongr

#print axioms p878zh_edge_exact
#print axioms p878zh_diag_exact
#print axioms p878zh_prefix_product_lower
#print axioms p878zh_edge_prefix_bound
#print axioms p878zh_diag_prefix_bound
end
end Lanzarini
