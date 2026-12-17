import P87_8v_GeneratorCore
import P87_8v_GeneratorClosure
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section
-- Exact original proof bodies. Imported to restore the physical group
-- conjunct of Proposition 10.1 without redoing finite deficit theorems.
theorem p878v_physical_group_exists (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
  ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
    (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x=U t (U r x)) ∧
    (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
        y=(-Complex.I) • (p871_minimal a b).closure v) ∧
    (∀ t k, 3*C*|t|<1 → U t (p871_powerL2 a b k) = p873_series a b (t:ℂ) k) := by
  obtain ⟨U,h0,hadd,hU⟩ := p878v_unitary_group_exists a b C hC ha hb hp
  refine ⟨U,h0,hadd,?_,hU⟩
  intro x y
  constructor
  · intro hy
    exact p878v_generator_reverse (p871_minimal a b) p872_dense_domain
      (p872_essentially_selfAdjoint_linear a b C hC hp hb) U h0
      (fun z => p878v_group_core_derivative a b C hC ha hb hp U hU z) x y hy
  · rintro ⟨v,hv,hy⟩
    rw [← hv,hy]
    exact p878v_generator_forward (p871_minimal a b) (p872_minimal_closable a b) U h0
      (fun z t => p878v_group_core_derivative_at a b C hC ha hb hp U hadd hU z t) v


theorem p878v_strong_continuity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (S : Submodule ℂ H) (hd : Dense (↑S : Set H))
    (hcont : ∀ x : S, Continuous (fun t : ℝ => U t x.val)) :
    ∀ x : H, Continuous (fun t : ℝ => U t x) := by
  intro x
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto (fun r : ℝ => U r x) (𝓝 t) (𝓝 (U t x))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hx : x ∈ closure (↑S : Set H) := by rw [hd.closure_eq]; exact Set.mem_univ x
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/4) (by positivity)
  have hc := (hcont ⟨y,hy⟩).continuousAt (x:=t)
  change Tendsto (fun r : ℝ => U r y) (𝓝 t) (𝓝 (U t y)) at hc
  rw [Metric.tendsto_nhds] at hc
  filter_upwards [hc (ε/4) (by positivity)] with r hr
  have h1 := (U r).isometry.dist_eq x y
  have h2 := (U t).isometry.dist_eq y x
  have h3 := dist_triangle (U r x) (U r y) (U t x)
  have h4 := dist_triangle (U r y) (U t y) (U t x)
  rw [dist_comm y x] at h2
  have hxy' : dist x y < ε/4 := hxy
  linarith


#print axioms p878v_physical_group_exists
#print axioms p878v_strong_continuity
end
end Lanzarini
