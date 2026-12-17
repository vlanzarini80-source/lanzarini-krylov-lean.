import P87_8ze_GroupIdentification
import P87_8v_UnitaryGroup
open Filter
open scoped Topology
namespace Lanzarini
noncomputable section

-- Material existence of the two groups (the certified orbit construction
-- used in Proposition 10.1), combined with the new reconstruction implication.
theorem p878ze_group_exists_and_identifies (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1)) :
    ∃ U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
      (∀ x, U 0 x=x) ∧ (∀ t r x, U (t+r) x=U t (U r x)) ∧
      (∀ x, V 0 x=x) ∧ (∀ t r x, V (t+r) x=V t (V r x)) ∧
      (∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k) ∧
      (∀ t k, 3*C*|t| < 1 → V t (p871_powerL2 c d k)=p873_series c d (t:ℂ) k) ∧
      AnalyticAt ℝ (p878ze_groupK a b U) 0 ∧ AnalyticAt ℝ (p878ze_groupQ a b U) 0 ∧
      AnalyticAt ℝ (p878ze_groupK c d V) 0 ∧ AnalyticAt ℝ (p878ze_groupQ c d V) 0 ∧
      ((∀ m, 1 ≤ m → iteratedDeriv (2*m) (p878ze_groupK a b U) 0 =
        iteratedDeriv (2*m) (p878ze_groupK c d V) 0) →
      (∀ m, 1 ≤ m → iteratedDeriv (2*m) (p878ze_groupQ a b U) 0 =
        iteratedDeriv (2*m) (p878ze_groupQ c d V) 0) →
      (∀ n, a n-c n=a 0-c 0) ∧ (∀ n, b (n+1)=d (n+1))) := by
  obtain ⟨U,hu0,huadd,hu⟩ := p878v_unitary_group_exists a b C hC ha hb hbp
  obtain ⟨V,hv0,hvadd,hv⟩ := p878v_unitary_group_exists c d C hC hc hd hdp
  obtain ⟨hku,hqu,_,_⟩ := p878ze_KQ_analytic_jet a b C R hC hR hCR ha hb
  obtain ⟨hkv,hqv,_,_⟩ := p878ze_KQ_analytic_jet c d C R hC hR hCR hc hd
  obtain ⟨eku,equ⟩ := p878ze_group_germ a b C R hC hR hCR ha hb U hu
  obtain ⟨ekv,eqv⟩ := p878ze_group_germ c d C R hC hR hCR hc hd V hv
  refine ⟨U,V,hu0,huadd,hv0,hvadd,hu,hv,?_,?_,?_,?_,?_⟩
  · exact (hku.hasFPowerSeriesAt.congr eku.symm).analyticAt
  · exact (hqu.hasFPowerSeriesAt.congr equ.symm).analyticAt
  · exact (hkv.hasFPowerSeriesAt.congr ekv.symm).analyticAt
  · exact (hqv.hasFPowerSeriesAt.congr eqv.symm).analyticAt
  · exact p878ze_group_identification a c b d C R hC hR hCR ha hc hb hd hbp hdp U V hu hv

#print axioms p878ze_group_exists_and_identifies
end
end Lanzarini
