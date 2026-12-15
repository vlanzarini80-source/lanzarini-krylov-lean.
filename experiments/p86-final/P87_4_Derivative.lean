import P87_3_GraphSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

def p874_term (a b : ℕ → ℝ) (s k : ℕ) (z : ℂ) : p871_L2 :=
  (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+s))

theorem p874_term_succ_deriv (a b : ℕ → ℝ) (s k : ℕ) (z : ℂ) :
    HasDerivAt (p874_term a b s (k+1))
      ((-Complex.I) • p874_term a b (s+1) k z) z := by
  have h : HasDerivAt (fun w : ℂ => -Complex.I*w) (-Complex.I) z := by
    simpa using (hasDerivAt_id z).const_mul (-Complex.I)
  have hd := ((h.pow (k+1)).div_const ((k+1).factorial:ℂ)).smul_const
    (p871_powerL2 a b (k+1+s))
  convert hd using 1
  unfold p874_term
  rw [smul_smul]
  have hi : k+1+s = k+(s+1) := by omega
  rw [hi]
  congr 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp <;> ring


theorem p874_uniform_series (a b : ℕ → ℝ) (C R : ℝ) (hC : 0 < C)
    (hR : 0 ≤ R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (s : ℕ) :
    TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, (-Complex.I) • p874_term a b s k z)
      (fun z => ∑' k, (-Complex.I) • p874_term a b s k z)
      atTop (Metric.ball (0:ℂ) R) := by
  let q : ℝ := 3*C*R
  let B : ℝ := (3*C)^s*((s+1).factorial:ℝ)
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [q]; positivity)]
    exact hCR
  have hm : Summable (fun k : ℕ => B*((k+(s+1)).choose (s+1):ℝ)*q^k) := by
    convert (summable_choose_mul_geometric_of_norm_lt_one (s+1) hq).mul_left B using 1
    funext k
    ring
  apply tendstoUniformlyOn_tsum_nat hm
  intro k z hz
  have hzR : ‖z‖ ≤ R := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hz.le
  unfold p874_term
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_smul, norm_div, norm_pow,
    norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hf : ‖(k.factorial:ℂ)‖ = (k.factorial:ℝ) := by simp
  rw [hf]
  calc
    _ ≤ (‖z‖^k/(k.factorial:ℝ))*((3*C)^(k+s)*((k+s+1).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (p871_norm_factorial a b C hC.le ha hb (k+s)) (by positivity)
    _ ≤ (R^k/(k.factorial:ℝ))*((3*C)^(k+s)*((k+s+1).factorial:ℝ)) := by
      gcongr
    _ = _ := by
      have hc : ((k+(s+1)).choose (s+1):ℝ)*(k.factorial:ℝ)*((s+1).factorial:ℝ) =
          ((k+s+1).factorial:ℝ) := by
        exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k (s+1))
      rw [pow_add (3*C) k s,← hc]
      dsimp [B,q]
      simp only [mul_pow]
      field_simp [show (k.factorial:ℝ) ≠ 0 by positivity] <;> ring

#print axioms p874_uniform_series


theorem p874_series_deriv (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (s : ℕ) :
    HasDerivAt (fun w => p873_series a b w s)
      ((-Complex.I) • p873_series a b z (s+1)) z := by
  have hc : 0 < 3*C := by positivity
  obtain ⟨R, hzR, hR⟩ := exists_between (show ‖z‖ < 1/(3*C) by
    apply (lt_div_iff₀ hc).2
    linarith)
  have hCR : 3*C*R < 1 := by
    have hh := (lt_div_iff₀ hc).mp hR
    linarith
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hzR.le
  let S := Metric.ball (0:ℂ) R
  have hball (w : ℂ) (hw : w ∈ S) : 3*C*‖w‖ < 1 := by
    have hw' : ‖w‖ < R := by simpa [S, Metric.mem_ball, dist_zero_right] using hw
    exact (mul_lt_mul_of_pos_left hw' hc).trans hCR
  have huni := p874_uniform_series a b C R hC hR0 hCR ha hb (s+1)
  have hder := hasDerivAt_of_tendstoUniformlyOn
    (f := fun N w => p874_term a b s 0 0 + ∑ k ∈ Finset.range N, p874_term a b s (k+1) w)
    (g := fun w => p873_series a b w s)
    Metric.isOpen_ball huni
    (Filter.Eventually.of_forall (fun N w _ => by
      have hh := HasDerivAt.fun_sum (u := Finset.range N)
        (fun k _ => p874_term_succ_deriv a b s k w)
      exact hh.const_add _))
    (fun w hw => by
      have hs : Summable (fun k => p874_term a b s k w) :=
        p871_shifted_series a b C hC ha hb w (hball w hw) s
      have ht := ((summable_nat_add_iff 1).2 hs).hasSum.tendsto_sum_nat
      have he : p874_term a b s 0 0 = p874_term a b s 0 w := by simp [p874_term]
      have hsum : p873_series a b w s =
          p874_term a b s 0 w + ∑' k, p874_term a b s (k+1) w :=
        hs.tsum_eq_zero_add
      change Tendsto (fun n => p874_term a b s 0 0 + ∑ k ∈ Finset.range n, p874_term a b s (k+1) w) atTop (𝓝 (p873_series a b w s))
      rw [hsum, ← he]
      exact tendsto_const_nhds.add ht)
    (show z ∈ S by simpa [S, Metric.mem_ball, dist_zero_right] using hzR)
  have hsum : (∑' k, (-Complex.I) • p874_term a b (s+1) k z) =
      (-Complex.I) • p873_series a b z (s+1) :=
    ((p871_shifted_series a b C hC ha hb z hz (s+1)).hasSum.const_smul (-Complex.I)).tsum_eq
  exact hder.congr_deriv hsum

#print axioms p874_series_deriv


theorem p874_series_zero (a b : ℕ → ℝ) (s : ℕ) :
    p873_series a b 0 s = p871_powerL2 a b s := by
  unfold p873_series
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

theorem p874_schrodinger (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*|t| < 1) :
    ∃ x : (p871_minimal a b).closure.domain, x.val = p873_series a b (t:ℂ) 0 ∧
      HasDerivAt (fun r : ℝ => p873_series a b (r:ℂ) 0)
        ((-Complex.I) • (p871_minimal a b).closure x) t := by
  have hz : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ht
  obtain ⟨x, hx, hAx⟩ := p873_closure_series_action a b C hC ha hb (t:ℂ) hz 0
  refine ⟨x, hx, ?_⟩
  rw [hAx]
  have h := (p874_series_deriv a b C hC ha hb (t:ℂ) hz 0).hasFDerivAt.restrictScalars ℝ
  have hd := (h.comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def] using hd

#print axioms p874_series_zero
#print axioms p874_schrodinger


theorem p874_selfAdjoint_symmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H)
    (hd : Dense (↑T.domain : Set H)) (hT : IsSelfAdjoint T) :
    T.IsFormalAdjoint T := by
  have hh := LinearPMap.adjoint_isFormalAdjoint hd
  rw [LinearPMap.isSelfAdjoint_def.mp hT] at hh
  exact hh

theorem p874_symmetric_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H)
    (hs : T.IsFormalAdjoint T) (u : ℝ → H) (t : ℝ) (x : T.domain)
    (hx : x.val = u t) (hu : HasDerivAt u ((-Complex.I) • T x) t) :
    HasDerivAt (fun r => inner ℂ (u r) (u r)) 0 t := by
  have hh := HasDerivAt.inner ℂ hu hu
  apply hh.congr_deriv
  rw [← hx, inner_smul_right, inner_smul_left, map_neg, Complex.conj_I, neg_neg]
  rw [hs x x]
  ring

theorem p874_symmetric_solution_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H)
    (hs : T.IsFormalAdjoint T) (u v : ℝ → H) (R : ℝ) (hR : 0 < R)
    (hu : ∀ t ∈ Metric.ball (0:ℝ) R, ∃ x : T.domain, x.val = u t ∧
      HasDerivAt u ((-Complex.I) • T x) t)
    (hv : ∀ t ∈ Metric.ball (0:ℝ) R, ∃ x : T.domain, x.val = v t ∧
      HasDerivAt v ((-Complex.I) • T x) t)
    (h0 : u 0 = v 0) (t : ℝ) (ht : t ∈ Metric.ball (0:ℝ) R) :
    u t = v t := by
  let w : ℝ → H := fun r => u r - v r
  let f : ℝ → ℂ := fun r => inner ℂ (w r) (w r)
  have he (r : ℝ) (hr : r ∈ Metric.ball (0:ℝ) R) : HasDerivAt f 0 r := by
    obtain ⟨x, hx, hux⟩ := hu r hr
    obtain ⟨y, hy, hvy⟩ := hv r hr
    have hh : HasDerivAt w ((-Complex.I) • T (x-y)) r := by
      have heq : T (x-y) = T x - T y := T.toFun.map_sub x y
      rw [heq, smul_sub]
      exact hux.sub hvy
    exact p874_symmetric_energy_deriv T hs w r (x-y) (by change x.val-y.val = _; rw [hx,hy]) hh
  have hz : (0:ℝ) ∈ Metric.ball (0:ℝ) R := by simpa [Metric.mem_ball] using hR
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℝ) R).isPreconnected
    (fun r hr => (he r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (he r hr).deriv) ht hz
  have hzero : f 0 = 0 := by simp [f,w,h0]
  have hw : w t = 0 := inner_self_eq_zero.mp (hconst.trans hzero)
  exact sub_eq_zero.mp hw

#print axioms p874_selfAdjoint_symmetric
#print axioms p874_symmetric_energy_deriv
#print axioms p874_symmetric_solution_unique


theorem p874_jacobi_evolution_unique (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (v : ℝ → p871_L2)
    (hv : ∀ t : ℝ, 3*C*|t| < 1 →
      ∃ x : (p871_minimal a b).closure.domain, x.val = v t ∧
        HasDerivAt v ((-Complex.I) • (p871_minimal a b).closure x) t)
    (h0 : v 0 = p871_powerL2 a b 0)
    (t : ℝ) (ht : 3*C*|t| < 1) :
    p873_series a b (t:ℂ) 0 = v t := by
  let T := (p871_minimal a b).closure
  have hd : Dense (↑T.domain : Set p871_L2) :=
    p872_dense_domain.mono (LinearPMap.domain_mono.monotone (p871_minimal a b).le_closure)
  have hsa : IsSelfAdjoint T :=
    p872_jacobi_closure_selfAdjoint a b hp (p871_carleman_divergence b C hC hp hb)
  have hs := p874_selfAdjoint_symmetric T hd hsa
  have hc : 0 < 3*C := by positivity
  have hR : 0 < 1/(3*C) := by positivity
  have hball (r : ℝ) (hr : r ∈ Metric.ball (0:ℝ) (1/(3*C))) : 3*C*|r| < 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    have hh := (lt_div_iff₀ hc).mp hr
    linarith
  apply p874_symmetric_solution_unique T hs (fun r : ℝ => p873_series a b (r:ℂ) 0) v
    (1/(3*C)) hR
  · intro r hr
    exact p874_schrodinger a b C hC ha hb r (hball r hr)
  · intro r hr
    exact hv r (hball r hr)
  · simpa using (p874_series_zero a b 0).trans h0.symm
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    apply (lt_div_iff₀ hc).2
    linarith

#print axioms p874_jacobi_evolution_unique


theorem p874_jacobi_norm_conserved (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) (t : ℝ) (ht : 3*C*|t| < 1) :
    ‖p873_series a b (t:ℂ) 0‖ = ‖p871_powerL2 a b 0‖ := by
  let T := (p871_minimal a b).closure
  let u : ℝ → p871_L2 := fun r => p873_series a b (r:ℂ) 0
  let f : ℝ → ℂ := fun r => inner ℂ (u r) (u r)
  have hd : Dense (↑T.domain : Set p871_L2) :=
    p872_dense_domain.mono (LinearPMap.domain_mono.monotone (p871_minimal a b).le_closure)
  have hs := p874_selfAdjoint_symmetric T hd
    (p872_jacobi_closure_selfAdjoint a b hp (p871_carleman_divergence b C hC hp hb))
  have hc : 0 < 3*C := by positivity
  have hR : 0 < 1/(3*C) := by positivity
  have he (r : ℝ) (hr : r ∈ Metric.ball (0:ℝ) (1/(3*C))) : HasDerivAt f 0 r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    have hh := (lt_div_iff₀ hc).mp hr
    obtain ⟨x,hx,hux⟩ := p874_schrodinger a b C hC ha hb r (by linarith)
    exact p874_symmetric_energy_deriv T hs u r x hx hux
  have hz : (0:ℝ) ∈ Metric.ball (0:ℝ) (1/(3*C)) := by simpa [Metric.mem_ball] using hR
  have ht' : t ∈ Metric.ball (0:ℝ) (1/(3*C)) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    apply (lt_div_iff₀ hc).2
    linarith
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℝ) (1/(3*C))).isPreconnected
    (fun r hr => (he r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (he r hr).deriv) ht' hz
  change inner ℂ (p873_series a b (t:ℂ) 0) (p873_series a b (t:ℂ) 0) =
    inner ℂ (p873_series a b (0:ℝ) 0) (p873_series a b (0:ℝ) 0) at hconst
  simp only [Complex.ofReal_zero, p874_series_zero, inner_self_eq_norm_sq_to_K] at hconst
  have hh : ‖p873_series a b (t:ℂ) 0‖ ^ 2 = ‖p871_powerL2 a b 0‖ ^ 2 := by
    exact_mod_cast hconst
  nlinarith [norm_nonneg (p873_series a b (t:ℂ) 0), norm_nonneg (p871_powerL2 a b 0)]

#print axioms p874_jacobi_norm_conserved

#print axioms p874_term_succ_deriv
end
end Lanzarini
