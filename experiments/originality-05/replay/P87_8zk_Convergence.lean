import P87_8zk_AnalyticNorm
namespace Lanzarini
noncomputable section
open Filter
open scoped Topology

-- The full sequence converges in every fixed weighted Taylor l1 norm.
theorem p878zk_distance_tendsto (R : ℝ) (hR : 0 < R) :
    Tendsto (p878zk_distance R) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := (Metric.tendsto_nhds.mp (p878zk_majorant_tail_tendsto R)) ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply eventually_atTop.2
  refine ⟨N+1,?_⟩
  intro m hm
  have hm1 : 1 ≤ m := by omega
  have ht := hN (2*m) (by omega)
  rw [Real.dist_eq,sub_zero] at ht ⊢
  obtain ⟨hd0,hd⟩ := p878zk_distance_tail R hR.le m hm1
  have htail0 : 0 ≤ ∑' k : ℕ, p878zk_majorant R (k+2*m) :=
    tsum_nonneg (fun _ => by unfold p878zk_majorant; positivity)
  rw [abs_of_nonneg htail0] at ht
  rw [abs_of_nonneg hd0]
  exact hd.trans_lt ht

-- Explicit negation of the continuity-at-flat-data epsilon/delta
-- implication on the physical image, at parameter tolerance 1/2.
theorem p878zk_no_continuity_at_flat (R : ℝ) (hR : 0 < R) :
    ¬ ∃ δ : ℝ, 0 < δ ∧
      ∀ m : ℕ, 1 ≤ m → p878zk_distance R m < δ →
        ∀ n : ℕ, |p878zk_bump m n-p878zk_flat n| < 1/2 := by
  rintro ⟨δ,hδ,h⟩
  obtain ⟨m,hm,hd,_,hs⟩ := p878zk_inverse_discontinuous_l1 R hR δ hδ
  have hc := h m hm hd m
  rw [hs] at hc
  norm_num at hc

#print axioms p878zk_distance_tendsto
#print axioms p878zk_no_continuity_at_flat
end
end Lanzarini
