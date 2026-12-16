import P87_8zs_OriginalBridge
import P87_8zu_Physical
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology
open Filter

theorem p878zu_flat_Q_zero (N : ℕ) (z : Fin N) (r : ℕ) :
    p878zr_Qcoeff N (fun _=>0) (fun _=>1) z r=0 := by
  have h := p878zt_Q_neg (fun _ : Fin N => 0) z r
  simp only [neg_zero] at h
  linarith

theorem p878zu_neg_admissible (A β : ℝ) (a b : ℕ → ℝ) (h : p878zl_admissible A β a b) :
    p878zl_admissible A β (fun n => -a n) b := by
  exact ⟨by rw [h.1,neg_zero],fun n => by simpa only [abs_neg] using h.2.1 n,h.2.2⟩

theorem p878zu_symmetric_term (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (m : ℕ) (hm : 1≤m)
    (r : ℕ) :
    p878zl_dataTerm 1 (p878zn_scaledBump t m) p878zk_edges
      (fun n => -p878zn_scaledBump t m n) p878zk_edges r = 2*p878zu_qTerm t m r := by
  let a := p878zn_scaledBump t m
  let c : ℕ→ℝ := fun n => -a n
  let z : Fin (r+2) := ⟨0,by omega⟩
  have ha (n : ℕ) : |a n|≤1 := by by_cases h : n=m <;> simp [a,p878zn_scaledBump,h,abs_of_nonneg ht,ht1]
  have h0 : a 0=0 := by simp [a,p878zn_scaledBump,show 0≠m by omega]
  have hc : ∀ n, |c n|≤1 := fun n => by simpa [c] using ha n
  have hc0 : c 0=0 := by simp [c,h0]
  obtain ⟨hk,hq⟩ := p878zk_cut_centered a h0 ha (r+2) z rfl r (by omega)
  obtain ⟨hk',hq'⟩ := p878zk_cut_centered c hc0 hc (r+2) z rfl r (by omega)
  change p878zl_dataTerm 1 a p878zk_edges c p878zk_edges r=_
  unfold p878zl_dataTerm p878zl_dataK p878zl_dataQ
  rw [hk,hq,hk',hq',p878zs_bridge_K_eq,p878zs_bridge_K_eq,p878zs_bridge_Q_eq,p878zs_bridge_Q_eq]
  change (|p878zr_Kcoeff _ (fun i => a i.val) (fun _=>1) z r -
       p878zr_Kcoeff _ (fun i => -a i.val) (fun _=>1) z r| +
       |p878zr_Qcoeff _ (fun i => a i.val) (fun _=>1) z r -
       p878zr_Qcoeff _ (fun i => -a i.val) (fun _=>1) z r|)*(1:ℝ)^r=_
  rw [p878zt_symmetric_K,p878zt_symmetric_Q,abs_zero,zero_add,one_pow,mul_one,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  unfold p878zu_qTerm
  dsimp only
  rw [p878zu_flat_Q_zero,sub_zero]
  rfl

theorem p878zu_symmetric_dist (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (m : ℕ) (hm : 1≤m) :
    p878zl_dataDist 1 (p878zn_scaledBump t m) p878zk_edges
      (fun n => -p878zn_scaledBump t m n) p878zk_edges = 2*(∑' r, p878zu_qTerm t m r) := by
  unfold p878zl_dataDist
  simp_rw [p878zu_symmetric_term t ht ht1 m hm]
  rw [tsum_mul_left]

theorem p878zu_semifinite_tail (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (m : ℕ) (hm : 1≤m) :
    p878zl_dataDist 1 (p878zn_scaledBump t m) p878zk_edges
      (fun n => -p878zn_scaledBump t m n) p878zk_edges*(m.factorial:ℝ)^2 ≤
        6*p878zu_q m*p878zr_expSum 12 := by
  rw [p878zu_symmetric_dist t ht ht1 m hm]
  linarith [p878zu_physical_tail t ht ht1 m hm]

theorem p878zu_scaled_tail (β R t : ℝ) (hβ : 0<β) (hR : 0<R) (hr : β*R=1)
    (ht : 0≤t) (ht1 : t≤1) (m : ℕ) (hm : 1≤m) :
    p878zl_dataDist R (p878zp_scale β (p878zn_scaledBump t m)) (p878zp_scale β p878zk_edges)
      (p878zp_scale β (fun n => -p878zn_scaledBump t m n)) (p878zp_scale β p878zk_edges) *
      (m.factorial:ℝ)^2 ≤ max 1 β*(6*p878zu_q m*p878zr_expSum 12) := by
  let a := p878zn_scaledBump t m
  let b := p878zk_edges
  let c : ℕ→ℝ := fun n => -a n
  have ha : p878zl_admissible 1 1 a b := p878zn_scaled_admissible 1 1 t (by norm_num) (by norm_num) ht ht1 m hm
  have hc : p878zl_admissible 1 1 c b := p878zu_neg_admissible 1 1 a b ha
  have hD := p878zp_data_scale_bound β R hβ hR.le a b c b ha hc
  rw [hr] at hD
  have hh := mul_le_mul_of_nonneg_right hD (show 0≤(m.factorial:ℝ)^2 by positivity)
  calc
    _ ≤ _ := hh
    _ = max 1 β*(p878zl_dataDist 1 a b c b*(m.factorial:ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (p878zu_semifinite_tail t ht ht1 m hm) (by positivity)

theorem p878zu_no_critical_beta_eq_one (A β R α H : ℝ)
    (hA : 1≤A) (hβ : 0<β) (hβA : β≤A) (hR : 0<R)
    (hr : β*R=1) (hα : 0<α) (hH : 0≤H) :
    ¬ p878zm_modulusFor A β R (p878zm_fact (2*α)) (p878zm_fact (2*α))
      (fun t => H*(max 0 t)^α) := by
  intro h
  let C := max 1 β*(6*p878zr_expSum 12)
  have hC : 0≤C := by dsimp [C]; exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (p878zr_expSum_nonneg _ (by norm_num)))
  have hz (m : ℕ) (hm : 1≤m) : 2*β ≤ H*(C*p878zu_q m)^α := by
    let a := p878zn_scaledBump 1 m
    let b := p878zk_edges
    let c : ℕ→ℝ := fun n => -a n
    let a' := p878zp_scale β a
    let b' := p878zp_scale β b
    let c' := p878zp_scale β c
    let w := p878zm_fact (2*α)
    let D := p878zl_dataDist R a' b' c' b'
    have ha : p878zl_admissible 1 1 a b := p878zn_scaled_admissible 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m hm
    have hc : p878zl_admissible 1 1 c b := p878zu_neg_admissible 1 1 a b ha
    have ha' := p878zp_scale_admissible A β hβ hβA a b ha
    have hc' := p878zp_scale_admissible A β hβ hβA c b hc
    have hD0 : 0≤D := p878zl_data_nonneg R hR.le a' b' c' b'
    have he := h.2 a' b' c' b' ha' hc'
    change p878zl_paramDist w w a' b' c' b' ≤ H*(max 0 D)^α at he
    rw [max_eq_right hD0] at he
    have hw := p878zm_fact_weights (2*α) (by positivity)
    have hp := (p878zl_param_le_iff A β 1 hA hβ w w a' b' c' b' hw ha' hc' _).mp he
    have hn := hp.1 m
    change w m*|β*a m-β*c m|≤H*D^α at hn
    have hval : a m=1 := by simp [a,p878zn_scaledBump]
    have hval' : c m=-1 := by simp [c,hval]
    rw [hval,hval',show β*1-β*(-1)=2*β by ring,abs_of_pos (by positivity : 0<2*β)] at hn
    have hf : 0<(m.factorial:ℝ) := by positivity
    have hfa : 0<(m.factorial:ℝ)^(2*α) := by positivity
    have hn' : 2*β/(m.factorial:ℝ)^(2*α)≤H*D^α := by
      convert hn using 1
      unfold w p878zm_fact
      ring
    have hs := (div_le_iff₀ hfa).mp hn'
    have hh : D*(m.factorial:ℝ)^2≤C*p878zu_q m := by
      have hh' := p878zu_scaled_tail β R 1 hβ hR hr (by norm_num) (by norm_num) m hm
      change D*(m.factorial:ℝ)^2≤_ at hh'
      dsimp [C]
      linarith
    have hpow := Real.rpow_le_rpow (mul_nonneg hD0 (by positivity)) hh hα.le
    rw [Real.mul_rpow hD0 (by positivity),p878zr_pow_rpow _ hf.le 2 α] at hpow
    have hpoweq : ((m.factorial:ℝ)^α)^2=(m.factorial:ℝ)^(2*α) := by
      rw [pow_two,←Real.rpow_add hf]; congr 1; ring
    rw [hpoweq] at hpow
    exact hs.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpow hH)
  have hlim := p878zu_q_tendsto.const_mul C
  rw [mul_zero] at hlim
  have hpow := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hlim
  rw [Real.zero_rpow hα.ne'] at hpow
  have hfinal := hpow.const_mul H
  rw [mul_zero] at hfinal
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hfinal β hβ)
  have ht := hN (N+1) (by omega)
  rw [Real.dist_eq,sub_zero] at ht
  change |H*(C*p878zu_q (N+1))^α|<β at ht
  linarith [hz (N+1) (by omega),le_abs_self (H*(C*p878zu_q (N+1))^α)]
end
end Lanzarini
