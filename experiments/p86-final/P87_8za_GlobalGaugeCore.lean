import P87_8za_GaugeSeries
import P87_8v_PhysicalGroup
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

-- Two bounded linear maps agreeing on the local cyclic orbit agree globally.
-- The proof differentiates the equality successively and uses the existing
-- certified density of the power span, not a spectral-theorem assumption.
theorem p878za_clm_eq_on_cyclic_orbit (a b : ℕ → ℝ)
    (hp : ∀ n, 0 < b (n+1)) (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (h0 : ∀ x, U 0 x=x)
    (hd : ∀ k t, HasDerivAt (fun r : ℝ => U r (p871_powerL2 a b k))
      ((-Complex.I) • U t (p871_powerL2 a b (k+1))) t)
    (T S : p871_L2 →L[ℂ] p871_L2)
    (h : (fun t : ℝ => T (U t (p871_powerL2 a b 0))) =ᶠ[𝓝 0]
      (fun t : ℝ => S (U t (p871_powerL2 a b 0)))) : T = S := by
  have he (k : ℕ) : (fun t : ℝ => T (U t (p871_powerL2 a b k))) =ᶠ[𝓝 0]
      (fun t : ℝ => S (U t (p871_powerL2 a b k))) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      filter_upwards [ih.eventuallyEq_nhds] with t ht
      have hT := (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd k t)
      have hS := (S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd k t)
      have heq := hT.deriv.symm.trans (ht.deriv_eq.trans hS.deriv)
      change T ((-Complex.I) • U t (p871_powerL2 a b (k+1))) =
        S ((-Complex.I) • U t (p871_powerL2 a b (k+1))) at heq
      rw [map_smul,map_smul] at heq
      have hh := congrArg (fun x : p871_L2 => (-Complex.I)⁻¹ • x) heq
      simpa only [smul_smul,inv_mul_cancel₀ (show -Complex.I ≠ 0 by simp),one_smul] using hh
  have hpow (k : ℕ) : T (p871_powerL2 a b k) = S (p871_powerL2 a b k) := by
    have hh := (he k).self_of_nhds
    simpa [h0] using hh
  have hspan : Set.EqOn T S (↑(Submodule.span ℂ (Set.range (p871_powerL2 a b))) : Set p871_L2) := by
    intro x hx
    apply Submodule.span_induction (p:=fun x _ => T x = S x) _ _ _ _ hx
    · rintro x ⟨k,rfl⟩
      exact hpow k
    · simp
    · intro x y _ _ hx hy
      simp only [map_add,hx,hy]
    · intro c x _ hx
      simp only [map_smul,hx]
  have hc := hspan.closure T.continuous S.continuous
  rw [(p878v_cyclic_span_dense a b hp).closure_eq] at hc
  exact ContinuousLinearMap.ext (fun x => hc (Set.mem_univ x))

def p878za_phase (d t : ℝ) : ℂ := Complex.exp (-Complex.I*(t:ℂ)*(d:ℂ))

theorem p878za_phase_add (d t r : ℝ) :
    p878za_phase d (t+r) = p878za_phase d t * p878za_phase d r := by
  unfold p878za_phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem p878za_group_gauge_local (a b : ℕ → ℝ) (d C : ℝ)
    (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hp : ∀ n, 0 < b (n+1))
    (U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (h0 : ∀ x, U 0 x=x)
    (hUadd : ∀ r s x, U (r+s) x=U r (U s x))
    (hVadd : ∀ r s x, V (r+s) x=V r (V s x))
    (hU : ∀ t k, 3*C*|t|<1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k)
    (hV : ∀ t k, 3*(C+|d|)*|t|<1 →
      V t (p871_powerL2 (fun n => a n+d) b k)=p873_series (fun n => a n+d) b (t:ℂ) k)
    (s : ℝ) (hs : 3*(C+|d|)*|s|<1) :
    ∀ x, V s x=p878za_phase d s • U s x := by
  let e := p871_powerL2 a b 0
  let I : Set ℝ := {t | 3*(C+|d|)*|t|<1}
  have ho : IsOpen I := isOpen_lt (continuous_const.mul continuous_abs) continuous_const
  have hphase (t : ℝ) (ht : t ∈ I) : V t e = p878za_phase d t • U t e := by
    have ht' : 3*C*|t|<1 := by
      change 3*(C+|d|)*|t|<1 at ht
      nlinarith [mul_nonneg (abs_nonneg d) (abs_nonneg t)]
    have he : e = p871_powerL2 (fun n => a n+d) b 0 := by apply lp.ext; rfl
    rw [show V t e = V t (p871_powerL2 (fun n => a n+d) b 0) by rw [he],
      hV t 0 ht,show U t e=U t (p871_powerL2 a b 0) by rfl,hU t 0 ht']
    apply lp.ext
    funext n
    change p873_series (fun j => a j+d) b (t:ℂ) 0 n =
      p878za_phase d t * p873_series a b (t:ℂ) 0 n
    rw [p878za_gauge_series a b d C hC ha hb (t:ℂ)
      (by simpa [I,Complex.norm_real,Real.norm_eq_abs] using ht) n,p878za_phase,mul_comm]
  let T := (V s).toLinearIsometry.toContinuousLinearMap
  let S := p878za_phase d s • (U s).toLinearIsometry.toContinuousLinearMap
  have ht0 : (0:ℝ) ∈ I := by simp [I]
  have hshift : ∀ᶠ t : ℝ in 𝓝 0, s+t ∈ I := by
    have hc : ContinuousAt (fun t : ℝ => s+t) 0 := by fun_prop
    apply hc.tendsto.eventually
    simpa using ho.mem_nhds (show s ∈ I from hs)
  have heq : (fun t : ℝ => T (U t e)) =ᶠ[𝓝 0] (fun t : ℝ => S (U t e)) := by
    filter_upwards [ho.mem_nhds ht0,hshift] with t ht hst
    have h := hphase (s+t) hst
    rw [hVadd,hUadd,hphase t ht,map_smul,p878za_phase_add,mul_smul] at h
    rw [smul_comm (p878za_phase d s) (p878za_phase d t)] at h
    change p878za_phase d t • V s (U t e) =
      p878za_phase d t • (p878za_phase d s • U s (U t e)) at h
    have hh := congrArg (fun x : p871_L2 => (p878za_phase d t)⁻¹ • x) h
    have hp0 : p878za_phase d t ≠ 0 := Complex.exp_ne_zero _
    change V s (U t e) = p878za_phase d s • U s (U t e)
    simpa only [smul_smul,← mul_assoc,inv_mul_cancel₀ hp0,one_mul,one_smul] using hh
  have hd (k : ℕ) (t : ℝ) : HasDerivAt
      (fun r : ℝ => U r (p871_powerL2 a b k)) ((-Complex.I) • U t (p871_powerL2 a b (k+1))) t := by
    have hh := p878v_group_core_derivative_at a b C hC ha hb hp U hUadd hU
      ⟨p871_powerL2 a b k,p871_power_domain a b k⟩ t
    rw [p871_power_step,map_smul] at hh
    exact hh
  have hTS := p878za_clm_eq_on_cyclic_orbit a b hp U h0 hd T S heq
  intro x
  exact congrArg (fun L : p871_L2 →L[ℂ] p871_L2 => L x) hTS

#print axioms p878za_clm_eq_on_cyclic_orbit
#print axioms p878za_phase_add
#print axioms p878za_group_gauge_local
end
end Lanzarini
