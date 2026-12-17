import P87_8zs_Critical
import P87_8zp_Scale
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology

theorem p878zs_bridge_jacobi_eq {N : ℕ} (a b : Fin N → ℝ) :
    jacobiComplex N a b = p878zr_jacobi a b := by
  ext i j
  rfl

theorem p878zs_bridge_K_eq {N : ℕ} (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    p878zd_Kcoeff N a b z r = p878zr_Kcoeff N a b z r := by
  unfold p878zd_Kcoeff p878zr_Kcoeff p878zd_U p878zr_U p878zb_phase p878zr_phase
  rw [p878zs_bridge_jacobi_eq]

theorem p878zs_bridge_Q_eq {N : ℕ} (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    p878za_scalarTaylorCoefficient N a b z r = p878zr_Qcoeff N a b z r := by
  unfold p878za_scalarTaylorCoefficient p878zr_Qcoeff p878zr_phase
  rw [p878zs_bridge_jacobi_eq]

theorem p878zs_bridge_bump_eq (t R : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    p878zl_dataDist R (p878zn_scaledBump t m) p878zk_edges p878zk_flat p878zk_edges =
      p878zr_bumpDist t R m := by
  unfold p878zl_dataDist p878zr_bumpDist
  apply tsum_congr
  intro r
  let z : Fin (r+2) := ⟨0,by omega⟩
  have ha (n : ℕ) : |p878zn_scaledBump t m n| ≤ 1 := by
    by_cases h : n=m <;> simp [p878zn_scaledBump,h,abs_of_nonneg ht,ht1]
  have h0 : p878zn_scaledBump t m 0 = 0 := by simp [p878zn_scaledBump,show 0≠m by omega]
  obtain ⟨hk,hq⟩ := p878zk_cut_centered _ h0 ha (r+2) z rfl r (by omega)
  obtain ⟨hk',hq'⟩ := p878zk_cut_centered p878zk_flat rfl (fun n => by simp [p878zk_flat]) (r+2) z rfl r (by omega)
  unfold p878zl_dataTerm p878zl_dataK p878zl_dataQ
  rw [hk,hq,hk',hq',p878zs_bridge_K_eq,p878zs_bridge_K_eq,p878zs_bridge_Q_eq,p878zs_bridge_Q_eq]
  rfl

theorem p878zs_no_fact_critical_beta_lt_one (A β R α H : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (hr : β*R < 1) (hα : 0 < α) (hH : 0 ≤ H) :
    ¬ p878zm_modulusFor A β R (p878zm_fact (2*α)) (p878zm_fact (2*α))
      (fun t => H*(max 0 t)^α) := by
  intro h
  let t : ℝ := 1
  have ht : 0 < t := by norm_num [t]
  have ht1 : t ≤ 1 := by norm_num [t]
  have hh := p878zs_no_critical_scaled β t R α H hβ ht ht1 hR hr hα hH
  apply hh
  intro m hm
  let a := p878zn_scaledBump t m
  let b := p878zk_edges
  let c := p878zk_flat
  let w := p878zm_fact (2*α)
  let a' := p878zp_scale β a
  let b' := p878zp_scale β b
  let c' := p878zp_scale β c
  have ha : p878zl_admissible 1 1 a b := p878zn_scaled_admissible 1 1 t (by norm_num) (by norm_num) ht.le ht1 m hm
  have hc : p878zl_admissible 1 1 c b := p878zl_flat_admissible 1 1 (by norm_num) (by norm_num)
  have ha' := p878zp_scale_admissible A β hβ hβA a b ha
  have hc' := p878zp_scale_admissible A β hβ hβA c b hc
  have hD := p878zp_data_scale_bound β R hβ hR.le a b c b ha hc
  have hD0 := p878zl_data_nonneg (β*R) (by positivity) a b c b
  have he := (h.2 a' b' c' b' ha' hc').trans (h.1 hD)
  change p878zl_paramDist w w a' b' c' b' ≤ H*(max 0 (max 1 β*p878zl_dataDist (β*R) a b c b))^α at he
  rw [max_eq_right (mul_nonneg (by positivity) hD0)] at he
  have hw := p878zm_fact_weights (2*α) (by positivity)
  have hp := (p878zl_param_le_iff A β 1 hA hβ w w a' b' c' b' hw ha' hc' _).mp he
  have hn := hp.1 m
  change w m*|β*a m-β*c m| ≤ _ at hn
  rw [←mul_sub,abs_mul,abs_of_pos hβ] at hn
  change _ ≤ H*(max 1 β*p878zl_dataDist (β*R) (p878zn_scaledBump t m) p878zk_edges p878zk_flat p878zk_edges)^α at hn
  rw [p878zs_bridge_bump_eq t (β*R) ht.le ht1 m hm] at hn
  simp [a,c,w,p878zn_scaledBump,p878zk_flat,p878zm_fact,abs_of_pos ht] at hn
  convert hn using 1 <;> ring

end
end Lanzarini
