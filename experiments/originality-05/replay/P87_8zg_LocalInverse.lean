import P87_8zf_PhysicalEquivalence
namespace Lanzarini
noncomputable section
open scoped BigOperators

def p878zg_D (m : ℕ) : ℝ := (2*(m:ℝ)-1)*(m.factorial:ℝ)^2
def p878zg_edgeScale (β : ℝ) (m : ℕ) : ℝ :=
  (m:ℝ)*(β^(m-1))^2*(2*β)/p878zg_D m
def p878zg_diagScale (β : ℝ) (m : ℕ) : ℝ :=
  (β^m)^2/(2*p878zg_D m)

theorem p878zg_D_pos (m : ℕ) (hm : 1 ≤ m) : 0 < p878zg_D m := by
  unfold p878zg_D
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 < 2*(m:ℝ)-1 := by linarith
  positivity

theorem p878zg_edgeScale_pos (β : ℝ) (hβ : 0 < β) (m : ℕ) (hm : 1 ≤ m) :
    0 < p878zg_edgeScale β m := by
  unfold p878zg_edgeScale
  have hD := p878zg_D_pos m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  positivity

theorem p878zg_diagScale_pos (β : ℝ) (hβ : 0 < β) (m : ℕ) (hm : 1 ≤ m) :
    0 < p878zg_diagScale β m := by
  unfold p878zg_diagScale
  have hD := p878zg_D_pos m hm
  positivity

theorem p878zg_B_lower {N : ℕ} (b : Fin N → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (m : ℕ) (hm : m < N) (hb : ∀ i, i.val+1 < N → β ≤ b i) :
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
      exact hb ⟨k,hkN⟩ (by simp; omega)

-- Earliest differing edge: exact matched prefix and bounded-away-from-zero
-- edges turn the verified coefficient identity into a quantitative inverse.
theorem p878zg_edge_local_bound {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (β : ℝ) (hβ : 0 < β)
    (hbp : ∀ i, i.val+1 < N → β ≤ b i) (hdp : ∀ i, i.val+1 < N → β ≤ d i)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i) :
    p878zg_edgeScale β m*|b ⟨m-1,by omega⟩-d ⟨m-1,by omega⟩| ≤
      |p878zd_Kcoeff N a b z (2*m)-p878zd_Kcoeff N c d z (2*m)| := by
  let i : Fin N := ⟨m-1,by omega⟩
  have hip : i.val+1 < N := by dsimp [i]; omega
  have hx := hbp i hip
  have hy := hdp i hip
  have hP := p878zg_B_lower b β hβ.le (m-1) (by omega) hbp
  have hP0 : 0 ≤ p878zb_B b (m-1) := (by positivity : 0 ≤ β^(m-1)).trans hP
  have hD := p878zg_D_pos m hm
  have hf := p878zd_K_centered_edge_formula a c b d m hm hmN z hz
    (by simpa [h0a,h0c] using ha)
    hb
  rw [sub_div,←p878zd_K_deriv,←p878zd_K_deriv] at hf
  change _ = (m:ℝ)*(p878zb_B b (m-1))^2*(b i^2-d i^2)/p878zg_D m at hf
  rw [hf]
  rw [show b i^2-d i^2=(b i-d i)*(b i+d i) by ring,abs_div,abs_mul,abs_mul,abs_mul]
  have hm' : (0:ℝ) ≤ m := by positivity
  have hsum : 0 ≤ b i+d i := by linarith
  rw [abs_of_nonneg hm',abs_of_nonneg (sq_nonneg (p878zb_B b (m-1))),abs_of_nonneg hsum,abs_of_pos hD]
  unfold p878zg_edgeScale
  change _*|b i-d i| ≤ _
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hD.le
  calc
    _ ≤ (m:ℝ)*(p878zb_B b (m-1))^2*(b i+d i)*|b i-d i| := by
      gcongr
      linarith
    _ = _ := by ring

-- Earliest differing centered diagonal with all incident prefix edges fixed.
theorem p878zg_diag_local_bound {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (β : ℝ) (hβ : 0 < β)
    (hbp : ∀ i, i.val+1 < N → β ≤ b i)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val < m → b i=d i) :
    p878zg_diagScale β m*|a ⟨m,hmN⟩-c ⟨m,hmN⟩| ≤
      |p878za_scalarTaylorCoefficient N a b z (2*m)-p878za_scalarTaylorCoefficient N c d z (2*m)| := by
  let u : Fin N := ⟨m,hmN⟩
  have hP := p878zg_B_lower b β hβ.le m hmN hbp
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
  unfold p878zg_diagScale
  change _*|a u-c u| ≤ _
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hden.le
  rw [mul_comm (|a u-c u|)]
  gcongr

#print axioms p878zg_D_pos
#print axioms p878zg_edgeScale_pos
#print axioms p878zg_diagScale_pos
#print axioms p878zg_B_lower
#print axioms p878zg_edge_local_bound
#print axioms p878zg_diag_local_bound
end
end Lanzarini
