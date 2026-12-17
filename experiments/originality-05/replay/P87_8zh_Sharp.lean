import P87_8zh_Exact
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem p878zh_const_product (N m : ℕ) (hm : m ≤ N) (β : ℝ) :
    p878zb_B (fun _ : Fin N => β) m = β^m := by
  unfold p878zb_B
  calc
    _ = ∏ _ ∈ Finset.range m, β := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [dif_pos (show k < N by have := Finset.mem_range.mp hk; omega)]
    _ = _ := by simp

-- Every depth admits an attained diagonal lower-slope example, not merely
-- the two-site counterexample of P87.8zg.
theorem p878zh_diag_scale_attained (m : ℕ) (hm : 1 ≤ m) (β : ℝ) (hβ : 0 < β) :
    ∃ a c b : Fin (m+1) → ℝ,
      a ⟨0,by omega⟩=0 ∧ c ⟨0,by omega⟩=0 ∧ (∀ i, b i=β) ∧
      (∀ i, i.val < m → a i=c i) ∧ |a ⟨m,by omega⟩-c ⟨m,by omega⟩|=1 ∧
      p878zd_Kcoeff (m+1) a b ⟨0,by omega⟩ (2*m)=p878zd_Kcoeff (m+1) c b ⟨0,by omega⟩ (2*m) ∧
      |p878za_scalarTaylorCoefficient (m+1) a b ⟨0,by omega⟩ (2*m)-
       p878za_scalarTaylorCoefficient (m+1) c b ⟨0,by omega⟩ (2*m)|=p878zg_diagScale β m := by
  let a : Fin (m+1) → ℝ := fun i => if i.val=m then 1 else 0
  let c : Fin (m+1) → ℝ := fun _ => 0
  let b : Fin (m+1) → ℝ := fun _ => β
  let z : Fin (m+1) := ⟨0,by omega⟩
  let u : Fin (m+1) := ⟨m,by omega⟩
  have haz : a z=0 := by simp [a,z,show 0≠m by omega]
  have hcz : c z=0 := rfl
  have hp (i : Fin (m+1)) (hi : i.val < m) : a i=c i := by
    simp [a,c,show i.val≠m by omega]
  have hdiag : |a u-c u|=1 := by simp [a,c,u]
  have hk := p878zh_edge_exact a c b b z rfl haz hcz m hm (by omega)
    hβ.le hβ.le hp (by intros; rfl)
  have heK : p878zd_Kcoeff (m+1) a b z (2*m)=p878zd_Kcoeff (m+1) c b z (2*m) := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    simpa using hk.symm
  have hq := p878zh_diag_exact a c b b z rfl haz hcz m hm (by omega) hp (by intros; rfl)
  change _*|a u-c u|=_ at hq
  rw [hdiag,mul_one,show p878zb_B b m=β^m from p878zh_const_product (m+1) m (by omega) β] at hq
  refine ⟨a,c,b,haz,hcz,fun _ => rfl,hp,hdiag,heK,?_⟩
  exact hq.symm

-- For every positive perturbation, its K slope is exactly sigma_b plus
-- a positive linear correction. This identifies the sharp infimum.
theorem p878zh_edge_slope_family (m : ℕ) (hm : 1 ≤ m) (β t : ℝ) (hβ : 0 < β) (ht : 0 < t) :
    ∃ a b d : Fin (m+1) → ℝ,
      (∀ i, a i=0) ∧ (∀ i, β ≤ b i) ∧ (∀ i, β ≤ d i) ∧
      (∀ i, i.val+1 < m → b i=d i) ∧
      |b ⟨m-1,by omega⟩-d ⟨m-1,by omega⟩|=t ∧
      |p878zd_Kcoeff (m+1) a b ⟨0,by omega⟩ (2*m)-
       p878zd_Kcoeff (m+1) a d ⟨0,by omega⟩ (2*m)|=
        (p878zg_edgeScale β m+((m:ℝ)*(β^(m-1))^2/p878zg_D m)*t)*t := by
  let a : Fin (m+1) → ℝ := fun _ => 0
  let b : Fin (m+1) → ℝ := fun _ => β
  let d : Fin (m+1) → ℝ := fun i => if i.val=m-1 then β+t else β
  let z : Fin (m+1) := ⟨0,by omega⟩
  let i : Fin (m+1) := ⟨m-1,by omega⟩
  have hd (j : Fin (m+1)) : β ≤ d j := by
    by_cases h : j.val=m-1 <;> simp [d,h,ht.le]
  have hp (j : Fin (m+1)) (hj : j.val+1 < m) : b j=d j := by simp [b,d,show j.val≠m-1 by omega]
  have hei : |b i-d i|=t := by
    simp [b,d,i,show β-(β+t) = -t by ring,abs_of_pos ht]
  have hk := p878zh_edge_exact a a b d z rfl rfl rfl m hm (by omega)
    hβ.le (hβ.le.trans (hd i)) (by intros; rfl) hp
  change _*|b i-d i|=_ at hk
  rw [hei,show p878zb_B b (m-1)=β^(m-1) from p878zh_const_product (m+1) (m-1) (by omega) β] at hk
  refine ⟨a,b,d,fun _ => rfl,fun _ => le_rfl,hd,hp,hei,?_⟩
  rw [←hk]
  unfold p878zg_edgeScale
  dsimp [b,d,i]
  simp only [ite_true]
  ring

-- Any strictly larger uniform lower slope fails, even though all edges are
-- bounded away from zero and all previous parameters coincide.
theorem p878zh_edge_scale_sharp (m : ℕ) (hm : 1 ≤ m) (β s : ℝ) (hβ : 0 < β)
    (hs : p878zg_edgeScale β m < s) :
    ∃ a b d : Fin (m+1) → ℝ,
      (∀ i, a i=0) ∧ (∀ i, β ≤ b i) ∧ (∀ i, β ≤ d i) ∧
      (∀ i, i.val+1 < m → b i=d i) ∧
      |p878zd_Kcoeff (m+1) a b ⟨0,by omega⟩ (2*m)-
       p878zd_Kcoeff (m+1) a d ⟨0,by omega⟩ (2*m)| <
      s*|b ⟨m-1,by omega⟩-d ⟨m-1,by omega⟩| := by
  let F := (m:ℝ)*(β^(m-1))^2/p878zg_D m
  have hF : 0 < F := by
    have := p878zg_D_pos m hm
    have : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    dsimp [F]; positivity
  let t := (s-p878zg_edgeScale β m)/(2*F)
  have ht : 0 < t := div_pos (sub_pos.mpr hs) (by positivity)
  obtain ⟨a,b,d,ha,hb,hd,hp,he,hk⟩ := p878zh_edge_slope_family m hm β t hβ ht
  refine ⟨a,b,d,ha,hb,hd,hp,?_⟩
  rw [hk,he]
  apply mul_lt_mul_of_pos_right _ ht
  change p878zg_edgeScale β m + F*t < s
  have hft : F*t=(s-p878zg_edgeScale β m)/2 := by
    dsimp [t]
    field_simp [hF.ne']
  linarith

#print axioms p878zh_const_product
#print axioms p878zh_diag_scale_attained
#print axioms p878zh_edge_slope_family
#print axioms p878zh_edge_scale_sharp
end
end Lanzarini
