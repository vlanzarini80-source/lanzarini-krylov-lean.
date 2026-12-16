import P87_8v_PhysicalGroup
open Filter Asymptotics
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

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

theorem p878v_physical_closure (a b : ℕ → ℝ) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hRS : R < S) (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
    ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
      (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x = U t (U r x)) ∧
      (∀ x, Continuous (fun t : ℝ => U t x)) ∧
      (∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
        ∃ v : (p871_minimal a b).closure.domain, v.val=x ∧
          y=(-Complex.I) • (p871_minimal a b).closure v) ∧
      (∀ s p : ℕ, TendstoUniformlyOn
        (fun N (t : ℝ) => ∑ n ∈ Finset.range N, (n:ℝ)^p *
          ‖iteratedDeriv s (fun r : ℝ => U r (p871_powerL2 a b 0) n) t‖^2)
        (fun t : ℝ => ∑' n : ℕ, (n:ℝ)^p *
          ‖iteratedDeriv s (fun r : ℝ => U r (p871_powerL2 a b 0) n) t‖^2)
        atTop (Metric.closedBall (0:ℝ) R)) ∧
      (∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=0 ∧
        ∀ᶠ t : ℝ in 𝓝[≠] 0, D (t:ℂ)=(p878u_groupDeficit a b U t:ℂ)) := by
  obtain ⟨U,h0,hadd,hgen,hU⟩ := p878v_physical_group_exists a b C hC ha hb hp
  have hCR : 3*C*‖(R:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  have hb1 : b 1 ≠ 0 := ne_of_gt (hp 0)
  obtain ⟨D,hD,hDz,hDe⟩ := p878v_holomorphic_removable a b C R hC hR hCR ha hb hb1
  refine ⟨U,h0,hadd,?_,hgen,?_,D,hD,hDz,?_⟩
  · apply p878v_strong_continuity U (p871_minimal a b).domain p872_dense_domain
    intro x
    exact continuous_iff_continuousAt.mpr (fun t =>
      (p878v_group_core_derivative_at a b C hC ha hb hp U hadd hU x t).continuousAt)
  · exact p878u_group_uniform_real_derivatives a b C R S hC hR hRS hCS ha hb hp U h0 hadd hgen
  · filter_upwards [hDe,(p878u_groupDeficit_eventually a b C hC ha hb hp U h0 hadd hgen).filter_mono nhdsWithin_le_nhds] with t ht he
    rw [ht,he]

#print axioms p878v_strong_continuity
#print axioms p878v_physical_closure
end
end Lanzarini
