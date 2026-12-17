import P87_8zn_Lipschitz
namespace Lanzarini
noncomputable section
open scoped Topology
open Filter

def p878zn_scaledBump (t : ℝ) (m n : ℕ) : ℝ := if n=m then t else 0

theorem p878zn_scaled_admissible (A β t : ℝ) (hA : 1 ≤ A) (hβA : β ≤ A)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    p878zl_admissible A β (p878zn_scaledBump t m) (p878zl_baseEdge β) := by
  refine ⟨?_,?_,fun _ => ⟨le_rfl,hβA⟩⟩
  · simp [p878zn_scaledBump,show 0 ≠ m by omega]
  · intro n
    by_cases hn : n=m
    · simp [p878zn_scaledBump,hn,abs_of_nonneg ht,ht1.trans hA]
    · simp [p878zn_scaledBump,hn,show 0 ≤ A by linarith]

theorem p878zn_scaled_param_lower (A β W t : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (w v : ℕ → ℝ) (hw : p878zl_weights W w v)
    (m : ℕ) (hm : 1 ≤ m) :
    w m*t ≤ p878zl_paramDist w v (p878zn_scaledBump t m) (p878zl_baseEdge β) p878zk_flat (p878zl_baseEdge β) := by
  have hh := (p878zl_param_le_iff A β W hA hβ w v _ _ _ _ hw
    (p878zn_scaled_admissible A β t hA hβA ht ht1 m hm) (p878zl_flat_admissible A β hA hβA) _).mp le_rfl
  simpa [p878zn_scaledBump,p878zk_flat,abs_of_nonneg ht] using hh.1 m

theorem p878zn_no_superlinear_holder (A β R W H α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R) (hH : 0 ≤ H) (hα : 1 < α)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) :
    ¬ p878zm_modulusFor A β R w v (fun t => H*(max 0 t)^α) := by
  intro h
  let L : ℝ := (1+A)*p878zm_expSum (24*A*R)
  have hL : 0 ≤ L := mul_nonneg (by positivity) (p878zm_expSum_nonneg _ (by positivity))
  let q : ℝ := (1/2:ℝ)^(α-1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    simpa using Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1) (show 0 < α-1 by linarith)
  have hh (n : ℕ) : w 1 ≤ (H*L^α)*q^n := by
    let t := (1/2:ℝ)^n
    have ht : 0 < t := by dsimp [t]; positivity
    have ht1 : t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ha := p878zn_scaled_admissible A β t hA hβA ht.le ht1 1 (by norm_num)
    have hc := p878zl_flat_admissible A β hA hβA
    have hd := p878zn_data_lipschitz A β R t hA hβ hR ht.le _ _ _ _ ha hc
      (fun j => by by_cases hj : j=1 <;> simp [p878zn_scaledBump,p878zk_flat,hj,abs_of_nonneg ht.le,ht.le])
      (fun j => by simp [ht.le])
    change _ ≤ t*L at hd
    have hp := p878zn_scaled_param_lower A β W t hA hβ hβA ht.le ht1 w v hw 1 (by norm_num)
    have hh := hp.trans ((h.2 _ _ _ _ ha hc).trans (h.1 hd))
    change w 1*t ≤ H*(max 0 (t*L))^α at hh
    rw [max_eq_right (mul_nonneg ht.le hL),Real.mul_rpow ht.le hL] at hh
    have hr : t^α = t*(q^n) := by
      have he : α = 1+(α-1) := by ring
      rw [he, Real.rpow_add ht,Real.rpow_one]
      congr 1
      dsimp [t,q]
      rw [p878zm_pow_rpow _ (by norm_num : (0:ℝ)≤1/2)]
    rw [hr] at hh
    apply (le_of_mul_le_mul_right ?_ ht)
    exact hh.trans_eq (by ring)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul (H*L^α)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (w 1/2) (by linarith [(hw.2.1 1).1]))
  have hN' := hN N le_rfl
  rw [Real.dist_eq,sub_zero] at hN'
  linarith [hh N,le_abs_self ((H*L^α)*q^N),(hw.2.1 1).1]

theorem p878zn_no_fact_superlinear_critical (A β R p H : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R) (hH : 0 ≤ H) (hp : 2 < p) :
    ¬ p878zm_modulusFor A β R (p878zm_fact p) (p878zm_fact p) (fun t => H*(max 0 t)^(p/2)) :=
  p878zn_no_superlinear_holder A β R 1 H (p/2) hA hβ hβA hR hH (by linarith)
    _ _ (p878zm_fact_weights p (by linarith))

end
end Lanzarini
