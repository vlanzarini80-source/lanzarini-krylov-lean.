import P87_8zk_SemiLocality
import P87_8zk_CoefficientBounds
namespace Lanzarini
noncomputable section

theorem p878zk_semi_coeff_bound (a : ℕ → ℝ) (h0 : a 0=0)
    (ha : ∀ n, |a n| ≤ 1) (r : ℕ) :
    |p878ze_KCoeff a p878zk_edges r| ≤ (r:ℝ)*6^r/(r.factorial:ℝ) ∧
    |p878ze_QCoeff a p878zk_edges r| ≤ (r:ℝ)*6^r/(r.factorial:ℝ) := by
  let M := r+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  obtain ⟨hk,hq⟩ := p878zk_cut_centered a h0 ha M z rfl r (by dsimp [M]; omega)
  rw [hk,hq]
  exact ⟨p878zk_K_coeff_bound _ _ (fun i => ha i.val) (by intro i; norm_num) z rfl r,
    p878zk_Q_coeff_bound _ _ (fun i => ha i.val) (by intro i; norm_num) z rfl r⟩

def p878zk_deltaK (m r : ℕ) : ℝ :=
  p878ze_KCoeff (p878zk_bump m) p878zk_edges r-p878ze_KCoeff p878zk_flat p878zk_edges r
def p878zk_deltaQ (m r : ℕ) : ℝ :=
  p878ze_QCoeff (p878zk_bump m) p878zk_edges r-p878ze_QCoeff p878zk_flat p878zk_edges r

theorem p878zk_difference_bound (m : ℕ) (hm : 1 ≤ m) (r : ℕ) :
    |p878zk_deltaK m r|+|p878zk_deltaQ m r| ≤
      if r < 2*m then 0 else 4*((r:ℝ)*6^r/(r.factorial:ℝ)) := by
  by_cases h : r < 2*m
  · rw [if_pos h]
    simp [p878zk_deltaK,p878zk_deltaQ,p878zk_semi_K_local m r hm (by omega),
      p878zk_semi_Q_local m r hm h]
  · rw [if_neg h]
    obtain ⟨hk,hq⟩ := p878zk_semi_coeff_bound (p878zk_bump m) (p878zk_bump_gauge m hm) (p878zk_bump_bound m) r
    obtain ⟨hk0,hq0⟩ := p878zk_semi_coeff_bound p878zk_flat rfl (by intro; simp [p878zk_flat]) r
    unfold p878zk_deltaK p878zk_deltaQ
    have hkD := abs_sub_le (p878ze_KCoeff (p878zk_bump m) p878zk_edges r) 0 (p878ze_KCoeff p878zk_flat p878zk_edges r)
    have hqD := abs_sub_le (p878ze_QCoeff (p878zk_bump m) p878zk_edges r) 0 (p878ze_QCoeff p878zk_flat p878zk_edges r)
    simp only [sub_zero,zero_sub,abs_neg] at hkD hqD
    linarith
#print axioms p878zk_semi_coeff_bound
#print axioms p878zk_difference_bound
end
end Lanzarini
