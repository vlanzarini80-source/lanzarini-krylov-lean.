import P86_3i3a_PhysicalWedgeSmooth

open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

set_option maxHeartbeats 400000 in
theorem p86_3i3b_bilateral (N : ℕ) (b : Fin N → ℝ) (i j : Fin N)
    (r : ℕ) (hi : i.val = 1) (hj : j.val = r+2) :
    (fun t : ℝ => p86_3i2_wedge N b i j 0 t -
      ((iteratedDeriv (r+4) (p86_3i2_wedge N b i j 0) 0) /
        ((r+4).factorial : ℂ)) * (t : ℂ)^(r+4))
      =O[𝓝 0] (fun t : ℝ => t^(r+6)) := by
  let f := p86_3i2_wedge N b i j 0
  have hs : ContDiff ℝ (⊤ : ℕ∞) f := p86_3i3_smooth N b i j
  have hall := (contDiff_iff_iteratedDeriv (n := (⊤ : ℕ∞))).mp hs
  have hfinite : ContDiff ℝ ((r+6 : ℕ) : WithTop ℕ∞) f := by
    apply (contDiff_iff_iteratedDeriv (n := ((r+6 : ℕ) : ℕ∞))).mpr
    exact ⟨fun k _ => hall.1 k le_top,
      fun k hk => hall.2 k (lt_of_lt_of_le hk le_top)⟩
  have ht := taylor_isLittleO (f := f) (n := r+6)
    (x₀ := 0) (s := Set.univ) (convex_univ)
    (Set.mem_univ 0) hfinite.contDiffOn
  simp only [nhdsWithin_univ, sub_zero] at ht
  have hp (t : ℝ) : taylorWithinEval f (r+6) Set.univ 0 t =
      ((iteratedDeriv (r+4) f 0) / ((r+4).factorial : ℂ)) * (t : ℂ)^(r+4) +
      ((iteratedDeriv (r+6) f 0) / ((r+6).factorial : ℂ)) * (t : ℂ)^(r+6) := by
    rw [taylor_within_apply]
    simp only [iteratedDerivWithin_univ, sub_zero]
    rw [show r+6+1 = (r+5+1)+1 by omega, Finset.sum_range_succ,
      show r+5+1 = (r+4+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hz : (∑ k ∈ Finset.range (r+4),
        ((k.factorial : ℝ)⁻¹ * t^k) • iteratedDeriv k f 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [p86_3i2_below_critical N b i j hi (by omega) k (by
        have := Finset.mem_range.mp hk
        omega)]
      simp
    rw [hz, p86_3i3_next_zero N b i j hi hj]
    simp [Complex.real_smul, div_eq_mul_inv]
    <;> ring
  have he : (fun t : ℝ => f t - taylorWithinEval f (r+6) Set.univ 0 t) +
      (fun t : ℝ => ((iteratedDeriv (r+6) f 0) / ((r+6).factorial : ℂ)) *
        (t : ℂ)^(r+6)) =
      (fun t : ℝ => f t - ((iteratedDeriv (r+4) f 0) /
        ((r+4).factorial : ℂ)) * (t : ℂ)^(r+4)) := by
    funext t
    simp only [Pi.add_apply, hp]
    ring
  have hc : (fun t : ℝ => ((iteratedDeriv (r+6) f 0) /
      ((r+6).factorial : ℂ)) * (t : ℂ)^(r+6)) =O[𝓝 0] (fun t : ℝ => t^(r+6)) := by
    apply Asymptotics.IsBigO.of_bound ‖(iteratedDeriv (r+6) f 0) / ((r+6).factorial : ℂ)‖
    filter_upwards [] with t
    simp [norm_pow]
  rw [← he]
  exact ht.isBigO.add hc

#print axioms p86_3i3b_bilateral
end
end Lanzarini
