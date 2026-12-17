import P87_8zf_Equivalence
open Filter
open scoped ENNReal Topology
namespace Lanzarini
noncomputable section

-- Stronger than the previously established germ bridge: equality at
-- each point of the common convergence interval.
theorem p878zf_group_pointwise (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU : ∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k)
    (t : ℝ) (ht : 3*C*|t| < 1) :
    p878ze_groupK a b U t=p878ze_K a b t ∧ p878ze_groupQ a b U t=p878ze_Q a b t := by
  have hz : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have hk : p878ze_groupK a b U t=p878ze_K a b t := by
    unfold p878ze_groupK p878ze_K
    rw [hU t 0 ht,p878ze_mix_zero a b C hC ha hb t hz,Complex.ofReal_re]
  refine ⟨hk,?_⟩
  unfold p878ze_groupQ p878ze_Q
  rw [hk,hU t 0 ht,hU t 1 ht,←p878ze_mix_coordinate a b C hC ha hb 1 t hz]

-- Physical interpretation relative to the actual evolutions, not formal
-- coefficients. The local orbit property is supplied by Proposition 10.1.
theorem p878zf_group_Q_operator (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU : ∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k)
    (t : ℝ) (ht : 3*C*|t| < 1) :
    ∃ x : (p871_minimal a b).closure.domain, ∃ v : p871_L2,
      x.val=U t (p871_powerL2 a b 0) ∧
      (∀ n, v n=(n:ℂ)*x.val n) ∧
      p878ze_groupQ a b U t = -(inner ℂ v ((p871_minimal a b).closure x - (a 0:ℂ) • x.val)).re := by
  have hz : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  obtain ⟨x,v,hx,hv,hq⟩ := p878ze_closure_Q a b C hC ha hb t hz
  exact ⟨x,v,hx.trans (hU t 0 ht).symm,hv,
    (p878zf_group_pointwise a b C hC ha hb U hU t ht).2.trans hq⟩

theorem p878zf_group_even_jet_equiv (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1))
    (U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU : ∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k)
    (hV : ∀ t k, 3*C*|t| < 1 → V t (p871_powerL2 c d k)=p873_series c d (t:ℂ) k) :
    (∀ m, 1 ≤ m → iteratedDeriv (2*m) (p878ze_groupK a b U) 0 =
      iteratedDeriv (2*m) (p878ze_groupK c d V) 0 ∧
      iteratedDeriv (2*m) (p878ze_groupQ a b U) 0 =
      iteratedDeriv (2*m) (p878ze_groupQ c d V) 0) ↔ p878zf_GaugeEq a c b d := by
  constructor
  · intro h
    exact p878ze_group_identification a c b d C R hC hR hCR ha hc hb hd hbp hdp U V hU hV
      (fun m hm => (h m hm).1) (fun m hm => (h m hm).2)
  · intro hg m _
    obtain ⟨ku,qu⟩ := p878ze_group_germ a b C R hC hR hCR ha hb U hU
    obtain ⟨kv,qv⟩ := p878ze_group_germ c d C R hC hR hCR hc hd V hV
    obtain ⟨hk,hq⟩ := p878zf_gauge_jets a c b d C R hC hR hCR ha hc hb hd hg (2*m)
    exact ⟨(ku.iteratedDeriv_eq _).trans (hk.trans (kv.iteratedDeriv_eq _).symm),
      (qu.iteratedDeriv_eq _).trans (hq.trans (qv.iteratedDeriv_eq _).symm)⟩

theorem p878zf_group_germ_equiv (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1))
    (U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU : ∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k)
    (hV : ∀ t k, 3*C*|t| < 1 → V t (p871_powerL2 c d k)=p873_series c d (t:ℂ) k) :
    (p878ze_groupK a b U =ᶠ[𝓝 0] p878ze_groupK c d V ∧
      p878ze_groupQ a b U =ᶠ[𝓝 0] p878ze_groupQ c d V) ↔ p878zf_GaugeEq a c b d := by
  constructor
  · rintro ⟨hk,hq⟩
    exact (p878zf_group_even_jet_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp U V hU hV).mp
      (fun m _ => ⟨hk.iteratedDeriv_eq (2*m),hq.iteratedDeriv_eq (2*m)⟩)
  · intro hg
    obtain ⟨ku,qu⟩ := p878ze_group_germ a b C R hC hR hCR ha hb U hU
    obtain ⟨kv,qv⟩ := p878ze_group_germ c d C R hC hR hCR hc hd V hV
    obtain ⟨hk,hq⟩ := p878zf_gauge_germ a c b d C R hC hR hCR ha hc hb hd hg
    exact ⟨ku.trans (hk.trans kv.symm),qu.trans (hq.trans qv.symm)⟩

theorem p878zf_group_interval_equiv (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1))
    (U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU : ∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k)
    (hV : ∀ t k, 3*C*|t| < 1 → V t (p871_powerL2 c d k)=p873_series c d (t:ℂ) k) :
    (∀ t : ℝ, 3*C*|t| < 1 → p878ze_groupK a b U t=p878ze_groupK c d V t ∧
      p878ze_groupQ a b U t=p878ze_groupQ c d V t) ↔ p878zf_GaugeEq a c b d := by
  constructor
  · intro h
    apply (p878zf_interval_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp).mp
    intro t ht
    obtain ⟨ku,qu⟩ := p878zf_group_pointwise a b C hC ha hb U hU t ht
    obtain ⟨kv,qv⟩ := p878zf_group_pointwise c d C hC hc hd V hV t ht
    exact ⟨ku.symm.trans ((h t ht).1.trans kv),qu.symm.trans ((h t ht).2.trans qv)⟩
  · intro hg t ht
    obtain ⟨ku,qu⟩ := p878zf_group_pointwise a b C hC ha hb U hU t ht
    obtain ⟨kv,qv⟩ := p878zf_group_pointwise c d C hC hc hd V hV t ht
    obtain ⟨hk,hq⟩ := p878zf_gauge_interval a c b d C R hC hR hCR ha hc hb hd hg t ht
    exact ⟨ku.trans (hk.trans kv.symm),qu.trans (hq.trans qv.symm)⟩

#print axioms p878zf_group_pointwise
#print axioms p878zf_group_Q_operator
#print axioms p878zf_group_even_jet_equiv
#print axioms p878zf_group_germ_equiv
#print axioms p878zf_group_interval_equiv
end
end Lanzarini
