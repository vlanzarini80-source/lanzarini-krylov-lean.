import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace Lanzarini

theorem p85_5b_taylor_single_term
    (g : ℝ → ℝ)
    (n : ℕ)
    (hzero :
      ∀ k : ℕ, k < n →
        iteratedDeriv k g 0 = 0)
    (t : ℝ) :
    taylorWithinEval g n Set.univ 0 t =
      (iteratedDeriv n g 0 /
        (Nat.factorial n : ℝ)) * t ^ n := by
  rw [taylor_within_apply]
  rw [Finset.sum_range_succ]
  have hsum :
      (∑ k ∈ Finset.range n,
        ((Nat.factorial k : ℝ)⁻¹ *
          (t - 0) ^ k) •
          iteratedDerivWithin k g Set.univ 0)
        = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k < n :=
      Finset.mem_range.mp hk
    simp [iteratedDerivWithin_univ,
      hzero k hkn]
  rw [hsum, zero_add]
  simp only [
    sub_zero,
    iteratedDerivWithin_univ,
    smul_eq_mul,
    div_eq_mul_inv]
  ring


theorem p85_5b_taylor_remainder_limit
    (g : ℝ → ℝ)
    (n : ℕ)
    (hg : ContDiff ℝ n g)
    (hzero :
      ∀ k : ℕ, k < n →
        iteratedDeriv k g 0 = 0) :
    Tendsto
      (fun t : ℝ =>
        (g t -
          (iteratedDeriv n g 0 /
            (Nat.factorial n : ℝ)) *
              t ^ n) / t ^ n)
      (𝓝 (0 : ℝ))
      (𝓝 (0 : ℝ)) := by
  have ht :=
    Real.taylor_tendsto
      (f := g)
      (n := n)
      (s := Set.univ)
      (x₀ := (0 : ℝ))
      (convex_univ)
      (Set.mem_univ _)
      hg.contDiffOn
  simpa only [
    nhdsWithin_univ,
    sub_zero,
    p85_5b_taylor_single_term g n hzero]
    using ht


theorem p85_5b_general_normalized_limit
    (g : ℝ → ℝ)
    (n : ℕ)
    (hg : ContDiff ℝ n g)
    (hzero :
      ∀ k : ℕ, k < n →
        iteratedDeriv k g 0 = 0) :
    Tendsto
      (fun t : ℝ => g t / t ^ n)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (iteratedDeriv n g 0 /
        (Nat.factorial n : ℝ))) := by
  let c : ℝ :=
    iteratedDeriv n g 0 /
      (Nat.factorial n : ℝ)

  have hrem :
      Tendsto
        (fun t : ℝ =>
          (g t - c * t ^ n) / t ^ n)
        (𝓝 (0 : ℝ))
        (𝓝 (0 : ℝ)) := by
    exact p85_5b_taylor_remainder_limit
      g n hg hzero

  have hpunct :
      Tendsto
        (fun t : ℝ =>
          (g t - c * t ^ n) / t ^ n)
        (𝓝[≠] (0 : ℝ))
        (𝓝 (0 : ℝ)) :=
    hrem.mono_left nhdsWithin_le_nhds

  have hc :
      Tendsto
        (fun _ : ℝ => c)
        (𝓝[≠] (0 : ℝ))
        (𝓝 c) :=
    tendsto_const_nhds

  have hadd :
      Tendsto
        (fun t : ℝ =>
          (g t - c * t ^ n) / t ^ n + c)
        (𝓝[≠] (0 : ℝ))
        (𝓝 c) := by
    simpa only [zero_add]
      using hpunct.add hc

  have hmem :
      ({0} : Set ℝ)ᶜ ∈
        𝓝[≠] (0 : ℝ) :=
    self_mem_nhdsWithin

  have heq :
      (fun t : ℝ =>
        (g t - c * t ^ n) / t ^ n + c)
      =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t : ℝ => g t / t ^ n) := by
    filter_upwards [hmem] with t ht

    have ht0 : t ≠ 0 := by
      simpa using ht

    have hpow : t ^ n ≠ 0 :=
      pow_ne_zero n ht0

    field_simp [hpow] <;> ring

  change Tendsto
    (fun t : ℝ => g t / t ^ n)
    (𝓝[≠] (0 : ℝ))
    (𝓝 c)

  exact hadd.congr' heq


#print axioms p85_5b_taylor_single_term
#print axioms p85_5b_taylor_remainder_limit
#print axioms p85_5b_general_normalized_limit

end Lanzarini
