import P87_8v_AnalyticIdentity
open Filter Asymptotics
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878v_analytic_bigO_all_orders (D : ℝ → ℝ) (hD : AnalyticAt ℝ D 0)
    (horders : ∀ n : ℕ, D =O[𝓝[≠] 0] (fun t : ℝ => t^n)) :
    ∀ᶠ t : ℝ in 𝓝 0, D t=0 := by
  by_contra hn
  obtain ⟨n,g,hg,hg0,he⟩ := hD.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have ho : D =o[𝓝[≠] 0] (fun t : ℝ => t^n) :=
    (horders (n+1)).trans_isLittleO
      ((isLittleO_pow_pow (𝕜:=ℝ) (show n < n+1 by omega)).mono nhdsWithin_le_nhds)
  have hl := ho.tendsto_div_nhds_zero
  have he' : (fun t : ℝ => D t / t^n) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ ({0} : Set ℝ)ᶜ)] with t ht ht0
    have ht' : t ≠ 0 := by simpa using ht0
    rw [ht,sub_zero,smul_eq_mul]
    field_simp [ht']
  have hl' : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 0) := hl.congr' he'
  have hg' : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 (g 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds hg.continuousAt
  exact hg0 (tendsto_nhds_unique hg' hl')

theorem p878v_physicalDeficit_flat_zero (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0)
    (horders : ∀ n : ℕ, p878_deficit a b =O[𝓝[≠] 0] (fun t : ℝ => t^n)) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, p878_deficit a b t=0 := by
  obtain ⟨D,hD,h0,he⟩ := p878v_deficit_removable a b C R hC hR hCR ha hb hb1
  have hDorders : ∀ n : ℕ, D =O[𝓝[≠] 0] (fun t : ℝ => t^n) := by
    intro n
    exact (horders n).congr' he Filter.EventuallyEq.rfl
  filter_upwards [(p878v_analytic_bigO_all_orders D hD hDorders).filter_mono nhdsWithin_le_nhds,he] with t ht ht'
  rw [ht',ht]

#print axioms p878v_analytic_bigO_all_orders
#print axioms p878v_physicalDeficit_flat_zero
end
end Lanzarini
