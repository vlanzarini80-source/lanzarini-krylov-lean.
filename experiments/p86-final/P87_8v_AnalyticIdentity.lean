import P87_8v_HolomorphicExtension
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878v_analytic_flat_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] (D : 𝕜 → 𝕜)
    (hD : AnalyticAt 𝕜 D 0) (hjets : ∀ k, iteratedDeriv k D 0 = 0) :
    ∀ᶠ t : 𝕜 in 𝓝 0, D t=0 := by
  have h := hD.hasFPowerSeriesAt
  have he : FormalMultilinearSeries.ofScalars 𝕜
      (fun n => iteratedDeriv n D 0 / (n.factorial:𝕜)) = 0 := by
    funext n
    change FormalMultilinearSeries.ofScalars 𝕜
      (fun n => iteratedDeriv n D 0 / (n.factorial:𝕜)) n = 0
    apply norm_eq_zero.mp
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp [hjets]
  rw [he] at h
  exact h.eventually_eq_zero

theorem p878v_quadratic_from_third_difference (f : ℕ → ℝ)
    (h0 : f 0 = 0)
    (h : ∀ n : ℕ, f (n+3)-3*f (n+2)+3*f (n+1)-f n=0) :
    ∃ A B : ℝ, ∀ n : ℕ, f n=A*(n:ℝ)^2+B*(n:ℝ) := by
  let A := (f 2-2*f 1)/2
  let B := f 1-A
  have hbase : ∀ n ≤ 2, f n = A*(n:ℝ)^2+B*(n:ℝ) := by
    intro n hn
    interval_cases n <;> norm_num [A,B,h0] <;> ring
  refine ⟨A,B,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · exact hbase n hn
    · have he : n = (n-3)+3 := by omega
      have hh := h (n-3)
      have h₀ := ih (n-3) (by omega)
      have h₁ := ih (n-3+1) (by omega)
      have h₂ := ih (n-3+2) (by omega)
      rw [h₀,h₁,h₂] at hh
      rw [he]
      push_cast at hh ⊢
      linarith [show A*((↑(n-3):ℝ)+3)^2+B*((↑(n-3):ℝ)+3) =
        3*(A*((↑(n-3):ℝ)+2)^2+B*((↑(n-3):ℝ)+2))-
        3*(A*((↑(n-3):ℝ)+1)^2+B*((↑(n-3):ℝ)+1))+
        (A*(↑(n-3):ℝ)^2+B*(↑(n-3):ℝ)) by ring]

#print axioms p878v_analytic_flat_zero
#print axioms p878v_quadratic_from_third_difference
end
end Lanzarini
