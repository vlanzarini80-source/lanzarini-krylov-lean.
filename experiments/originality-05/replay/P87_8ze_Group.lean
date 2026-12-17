import P87_8ze_Mixed
open Filter
open scoped ENNReal Topology
namespace Lanzarini
noncomputable section

def p878ze_groupK (a b : ℕ → ℝ) (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n:ℝ)*‖U t (p871_powerL2 a b 0) n‖^2

def p878ze_groupQ (a b : ℕ → ℝ) (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2) (t : ℝ) : ℝ :=
  -(∑' n : ℕ, (n:ℂ)*star (U t (p871_powerL2 a b 0) n)*
       U t (p871_powerL2 a b 1) n).re + a 0*p878ze_groupK a b U t

-- The explicit local orbit identity is the corresponding certified conjunct
-- of p878w_integrated_prop101; the new bridge does not assume any Taylor data.
theorem p878ze_group_germ (a b : ℕ → ℝ) (C R : ℝ) (hC : 0 < C) (hR : 0 < R)
    (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU : ∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k) :
    p878ze_groupK a b U =ᶠ[𝓝 0] p878ze_K a b ∧
    p878ze_groupQ a b U =ᶠ[𝓝 0] p878ze_Q a b := by
  have he : ∀ᶠ t : ℝ in 𝓝 0,
      p878ze_groupK a b U t=p878ze_K a b t ∧ p878ze_groupQ a b U t=p878ze_Q a b t := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hR] with t ht
    have h : |t| < R := by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    have ht' : 3*C*|t| < 1 := (mul_le_mul_of_nonneg_left h.le (by positivity)).trans_lt hCR
    have hz : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht'
    have hk : p878ze_groupK a b U t=p878ze_K a b t := by
      unfold p878ze_groupK p878ze_K
      rw [hU t 0 ht', p878ze_mix_zero a b C hC ha hb t hz,Complex.ofReal_re]
    refine ⟨hk,?_⟩
    unfold p878ze_groupQ p878ze_Q
    rw [hk,hU t 0 ht',hU t 1 ht',←p878ze_mix_coordinate a b C hC ha hb 1 t hz]
  exact ⟨he.mono fun _ h => h.1,he.mono fun _ h => h.2⟩

theorem p878ze_closure_Q (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) :
    ∃ x : (p871_minimal a b).closure.domain, ∃ v : p871_L2,
      x.val=p873_series a b (t:ℂ) 0 ∧
      (∀ n, v n=(n:ℂ)*x.val n) ∧
      p878ze_Q a b t = -(inner ℂ v ((p871_minimal a b).closure x - (a 0:ℂ) • x.val)).re := by
  obtain ⟨x,hx,hHx⟩ := p873_closure_series_action a b C hC ha hb (t:ℂ) ht 0
  let v := p878_numberedSeries a b 1 0 (t:ℂ)
  have hv : ∀ n, v n=(n:ℂ)*x.val n := by
    intro n
    rw [hx]
    simpa [v,p877_number] using p878ze_shift_coord a b C hC ha hb (t:ℂ) ht 1 0 n
  have he (s : ℕ) : p878_numberedSeries a b 0 s (t:ℂ) = p873_series a b (t:ℂ) s := by
    apply lp.ext
    funext n
    simpa [p877_number] using p878ze_shift_coord a b C hC ha hb (t:ℂ) ht 0 s n
  refine ⟨x,v,hx,hv,?_⟩
  unfold p878ze_Q p878ze_K p878ze_mix
  rw [he 0,he 1,hx,hHx,inner_sub_right,inner_smul_right]
  simp [Complex.sub_re,Complex.mul_re]
  ring

#print axioms p878ze_group_germ
#print axioms p878ze_closure_Q
end
end Lanzarini
