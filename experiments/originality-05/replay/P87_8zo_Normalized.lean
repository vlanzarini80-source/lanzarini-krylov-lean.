import P87_8zo_Triangular
namespace Lanzarini
noncomputable section
open scoped BigOperators

def p878zo_normFactor (m : ℕ) : ℝ := (m.factorial:ℝ)^2
def p878zo_normEdge (β : ℝ) (m : ℕ) : ℝ := p878zo_normFactor m*p878zg_edgeScale β m
def p878zo_normDiag (β : ℝ) (m : ℕ) : ℝ := p878zo_normFactor m*p878zg_diagScale β m

theorem p878zo_normEdge_formula (β : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    p878zo_normEdge β m = (m:ℝ)*(β^(m-1))^2*(2*β)/(2*(m:ℝ)-1) := by
  unfold p878zo_normEdge p878zo_normFactor p878zg_edgeScale p878zg_D
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 < 2*(m:ℝ)-1 := by linarith
  field_simp
  <;> ring

theorem p878zo_normDiag_formula (β : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    p878zo_normDiag β m = (β^m)^2/(2*(2*(m:ℝ)-1)) := by
  unfold p878zo_normDiag p878zo_normFactor p878zg_diagScale p878zg_D
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 < 2*(m:ℝ)-1 := by linarith
  field_simp
  <;> ring

def p878zo_resK (a b c d : ℕ → ℝ) (m : ℕ) : ℝ :=
  p878zo_normFactor m * (p878zl_dataK a b c d (2*m) -
    ∑ j ∈ Finset.range m, p878zo_incK a b c d j (2*m))
def p878zo_resQ (a b c d : ℕ → ℝ) (m : ℕ) : ℝ :=
  p878zo_normFactor m * (p878zl_dataQ a b c d (2*m) -
    (∑ j ∈ Finset.range m, p878zo_incQ a b c d j (2*m)) - p878zo_edgeQ a b c d m (2*m))

-- Exact signed residuals: earlier influences can cancel before abs.
theorem p878zo_residual_exact (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (m : ℕ) :
    p878zo_resK a b c d m=p878zo_normFactor m*p878zo_incK a b c d m (2*m) ∧
    p878zo_resQ a b c d m=p878zo_normFactor m*p878zo_diagQ a b c d m (2*m) := by
  obtain ⟨hk,hq⟩ := p878zo_even_telescope A β hA hβ a b c d ha hc m
  rw [Finset.sum_range_succ] at hk hq
  rw [p878zo_splitQ a b c d m (2*m)] at hq
  constructor
  · unfold p878zo_resK
    rw [hk]
    ring
  · unfold p878zo_resQ
    rw [hq]
    ring

theorem p878zo_normalized_inverse_row (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (hm : 1 ≤ m) :
    |b m-d m| ≤ |p878zo_resK a b c d m|/p878zo_normEdge β m ∧
    |a m-c m| ≤ |p878zo_resQ a b c d m|/p878zo_normDiag β m := by
  obtain ⟨hk,hq⟩ := p878zo_residual_exact A β hA hβ a b c d ha hc m
  have hF : 0 < p878zo_normFactor m := by unfold p878zo_normFactor; positivity
  constructor
  · rw [hk,abs_mul,abs_of_pos hF]
    apply (le_div_iff₀ (mul_pos hF (p878zg_edgeScale_pos β hβ m hm))).mpr
    calc
      _ = p878zo_normFactor m*(p878zg_edgeScale β m*|b m-d m|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (p878zo_top_edge A β hA hβ a b c d ha hc m hm) hF.le
  · rw [hq,abs_mul,abs_of_pos hF]
    apply (le_div_iff₀ (mul_pos hF (p878zg_diagScale_pos β hβ m hm))).mpr
    calc
      _ = p878zo_normFactor m*(p878zg_diagScale β m*|a m-c m|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (p878zo_top_diag A β hA hβ a b c d ha hc m hm) hF.le

theorem p878zo_inc_zero_gauge (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (r : ℕ) :
    p878zo_incK a b c d 0 r=0 ∧ p878zo_incQ a b c d 0 r=0 := by
  let M := r+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a' := p878zo_hybrid a c 1
  let c' := p878zo_hybrid a c 0
  let b' := p878zo_hybrid b d 1
  let d' := p878zo_hybrid b d 0
  have ha' := p878zo_hybrid_admissible A β a b c d ha hc 1 1
  have hc' := p878zo_hybrid_admissible A β a b c d ha hc 0 0
  obtain ⟨hk,hq⟩ := p878zl_cut A β hA hβ a' b' ha' M z rfl r (by dsimp [M]; omega)
  obtain ⟨hk',hq'⟩ := p878zl_cut A β hA hβ c' d' hc' M z rfl r (by dsimp [M]; omega)
  have he : (fun i : Fin M => a' i.val) = (fun i : Fin M => c' i.val) := by
    funext i
    by_cases hn : i.val=0
    · simp [a',c',p878zo_hybrid,hn,ha.1,hc.1]
    · simp [a',c',p878zo_hybrid,show ¬ i.val < 1 by omega]
  have hb : p878_finB M b'=p878_finB M d' := by
    funext i
    simp [p878_finB,b',d',p878zo_hybrid]
  unfold p878zo_incK p878zo_incQ p878zl_dataK p878zl_dataQ
  change p878ze_KCoeff a' b' r-p878ze_KCoeff c' d' r=0 ∧
    p878ze_QCoeff a' b' r-p878ze_QCoeff c' d' r=0
  rw [hk,hk',hq,hq',he,hb]
  simp

end
end Lanzarini
