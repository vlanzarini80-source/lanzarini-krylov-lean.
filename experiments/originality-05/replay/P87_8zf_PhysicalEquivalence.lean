import P87_8zf_Group
import P87_8zf_PhysicalImports
open Filter
open scoped ENNReal Topology
namespace Lanzarini
noncomputable section

-- Precisely the physical-group part (first five conjuncts) of
-- p878w_integrated_prop101; not a redefinition of the full proposition.
def p878zf_Prop101Physical (a b : ℕ → ℝ) (C : ℝ)
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2) : Prop :=
  (∀ x, U 0 x=x) ∧ (∀ t r x, U (t+r) x=U t (U r x)) ∧
  (∀ x, Continuous (fun t : ℝ => U t x)) ∧
  (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
    ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
      y=(-Complex.I) • (p871_minimal a b).closure v) ∧
  (∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k)

-- Use the very construction and continuity proof of Prop. 10.1.
theorem p878zf_prop101_physical (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n : ℕ, 0 < b (n+1)) :
    ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2, p878zf_Prop101Physical a b C U := by
  obtain ⟨U,h0,hadd,hgen,hU⟩ := p878v_physical_group_exists a b C hC ha hb hp
  refine ⟨U,h0,hadd,?_,hgen,hU⟩
  apply p878v_strong_continuity U (p871_minimal a b).domain p872_dense_domain
  intro x
  exact continuous_iff_continuousAt.mpr (fun t =>
    (p878v_group_core_derivative_at a b C hC ha hb hp U hadd hU x t).continuousAt)

-- All-orders gauge equivalence for any physical Prop.10.1 witnesses.
theorem p878zf_group_all_jet_equiv (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1))
    (U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU : p878zf_Prop101Physical a b C U) (hV : p878zf_Prop101Physical c d C V) :
    (∀ r, iteratedDeriv r (p878ze_groupK a b U) 0 =
      iteratedDeriv r (p878ze_groupK c d V) 0 ∧
      iteratedDeriv r (p878ze_groupQ a b U) 0 =
      iteratedDeriv r (p878ze_groupQ c d V) 0) ↔ p878zf_GaugeEq a c b d := by
  have hu := hU.2.2.2.2
  have hv := hV.2.2.2.2
  constructor
  · intro h
    exact (p878zf_group_even_jet_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp U V hu hv).mp
      (fun m _ => h (2*m))
  · intro hg r
    obtain ⟨hk,hq⟩ := (p878zf_group_germ_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp U V hu hv).mpr hg
    exact ⟨hk.iteratedDeriv_eq r,hq.iteratedDeriv_eq r⟩

theorem p878zf_group_analytic (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU : p878zf_Prop101Physical a b C U) :
    AnalyticAt ℝ (p878ze_groupK a b U) 0 ∧ AnalyticAt ℝ (p878ze_groupQ a b U) 0 := by
  obtain ⟨hk,hq,_,_⟩ := p878ze_KQ_analytic_jet a b C R hC hR hCR ha hb
  obtain ⟨eku,equ⟩ := p878ze_group_germ a b C R hC hR hCR ha hb U hU.2.2.2.2
  exact ⟨(hk.hasFPowerSeriesAt.congr eku.symm).analyticAt,
    (hq.hasFPowerSeriesAt.congr equ.symm).analyticAt⟩

-- The two groups are genuine strongly continuous unitary groups with
-- the closure of the Jacobi operator as generator (up to -i).
theorem p878zf_physical_group_equivalence (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1)) :
    ∃ U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
      p878zf_Prop101Physical a b C U ∧ p878zf_Prop101Physical c d C V ∧
      AnalyticAt ℝ (p878ze_groupK a b U) 0 ∧ AnalyticAt ℝ (p878ze_groupQ a b U) 0 ∧
      AnalyticAt ℝ (p878ze_groupK c d V) 0 ∧ AnalyticAt ℝ (p878ze_groupQ c d V) 0 ∧
      ((∀ m, 1 ≤ m → iteratedDeriv (2*m) (p878ze_groupK a b U) 0 =
        iteratedDeriv (2*m) (p878ze_groupK c d V) 0 ∧
        iteratedDeriv (2*m) (p878ze_groupQ a b U) 0 =
        iteratedDeriv (2*m) (p878ze_groupQ c d V) 0) ↔ p878zf_GaugeEq a c b d) ∧
      ((∀ r, iteratedDeriv r (p878ze_groupK a b U) 0 =
        iteratedDeriv r (p878ze_groupK c d V) 0 ∧
        iteratedDeriv r (p878ze_groupQ a b U) 0 =
        iteratedDeriv r (p878ze_groupQ c d V) 0) ↔ p878zf_GaugeEq a c b d) ∧
      ((p878ze_groupK a b U =ᶠ[𝓝 0] p878ze_groupK c d V ∧
        p878ze_groupQ a b U =ᶠ[𝓝 0] p878ze_groupQ c d V) ↔ p878zf_GaugeEq a c b d) ∧
      ((∀ t : ℝ, 3*C*|t| < 1 → p878ze_groupK a b U t=p878ze_groupK c d V t ∧
        p878ze_groupQ a b U t=p878ze_groupQ c d V t) ↔ p878zf_GaugeEq a c b d) := by
  obtain ⟨U,hU⟩ := p878zf_prop101_physical a b C hC ha hb hbp
  obtain ⟨V,hV⟩ := p878zf_prop101_physical c d C hC hc hd hdp
  obtain ⟨ka,qa⟩ := p878zf_group_analytic a b C R hC hR hCR ha hb U hU
  obtain ⟨kc,qc⟩ := p878zf_group_analytic c d C R hC hR hCR hc hd V hV
  have hu := hU.2.2.2.2
  have hv := hV.2.2.2.2
  exact ⟨U,V,hU,hV,ka,qa,kc,qc,
    p878zf_group_even_jet_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp U V hu hv,
    p878zf_group_all_jet_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp U V hU hV,
    p878zf_group_germ_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp U V hu hv,
    p878zf_group_interval_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp U V hu hv⟩

#print axioms p878zf_Prop101Physical
#print axioms p878zf_prop101_physical
#print axioms p878zf_group_all_jet_equiv
#print axioms p878zf_group_analytic
#print axioms p878zf_physical_group_equivalence
end
end Lanzarini
