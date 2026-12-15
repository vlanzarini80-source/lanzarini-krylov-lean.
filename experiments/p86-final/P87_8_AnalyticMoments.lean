import P87_8_PhysicalDeficitTransfer
open Filter Asymptotics
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

def p878_numberedShift (a b : ℕ → ℝ) (m s k : ℕ) (z : ℂ) : p871_L2 :=
  (((-Complex.I*z)^k/(k.factorial:ℂ)) • p877_numberedPower a b m (k+s))

def p878_numberedSeries (a b : ℕ → ℝ) (m s : ℕ) (z : ℂ) : p871_L2 :=
  ∑' k, p878_numberedShift a b m s k z

theorem p878_numberedShift_bound (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 ≤ R)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (m s k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖p878_numberedShift a b m s k z‖ ≤
      ((3*C)^s*((s+1).factorial:ℝ)) *
      (((k:ℝ)+1)^m*((s:ℝ)+1)^m) *
      ((k+(s+1)).choose (s+1):ℝ)*(3*C*R)^k := by
  unfold p878_numberedShift
  rw [norm_smul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hf : ‖(k.factorial:ℂ)‖ = (k.factorial:ℝ) := by simp
  rw [hf]
  have hp : ((k+s:ℕ):ℝ)+1 ≤ ((k:ℝ)+1)*((s:ℝ)+1) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k:ℝ)) (Nat.cast_nonneg s : 0 ≤ (s:ℝ))]
  have hn := p877_numberedPower_norm a b m (k+s)
  have hm := p871_mass_factorial a b C hC.le ha hb (k+s)
  have hc : ((k+(s+1)).choose (s+1):ℝ)*(k.factorial:ℝ)*((s+1).factorial:ℝ) =
      ((k+s+1).factorial:ℝ) := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k (s+1))
  calc
    _ ≤ (R^k/(k.factorial:ℝ))*((((k:ℝ)+1)*((s:ℝ)+1))^m*
        ((3*C)^(k+s)*((k+s+1).factorial:ℝ))) := by
      gcongr
      exact hn.trans (by gcongr)
    _ = _ := by
      rw [pow_add (3*C) k s, ← hc]
      simp only [mul_pow]
      field_simp [show (k.factorial:ℝ) ≠ 0 by positivity] <;> ring

theorem p878_numberedShift_succ_deriv (a b : ℕ → ℝ) (m s k : ℕ) (z : ℂ) :
    HasDerivAt (p878_numberedShift a b m s (k+1))
      ((-Complex.I) • p878_numberedShift a b m (s+1) k z) z := by
  have h : HasDerivAt (fun w : ℂ => -Complex.I*w) (-Complex.I) z := by
    simpa using (hasDerivAt_id z).const_mul (-Complex.I)
  have hd := ((h.pow (k+1)).div_const ((k+1).factorial:ℂ)).smul_const
    (p877_numberedPower a b m (k+1+s))
  convert hd using 1
  unfold p878_numberedShift
  rw [smul_smul]
  have hi : k+1+s = k+(s+1) := by omega
  rw [hi]
  congr 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp <;> ring

-- A generic uniform derivative theorem: majorant and convergence are explicit
-- hypotheses, to be discharged by the Jacobi bounds in the next lemma.
theorem p878_numberedSeries_deriv_of_majorant (a b : ℕ → ℝ) (m s : ℕ)
    (R : ℝ) (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) R)
    (B : ℕ → ℝ) (hB : Summable B)
    (hbound : ∀ k w, w ∈ Metric.ball (0:ℂ) R →
        ‖(-Complex.I) • p878_numberedShift a b m (s+1) k w‖ ≤ B k)
    (hs : ∀ w ∈ Metric.ball (0:ℂ) R,
        Summable (fun k => p878_numberedShift a b m s k w))
    (hs1 : Summable (fun k => p878_numberedShift a b m (s+1) k z)) :
    HasDerivAt (p878_numberedSeries a b m s)
      ((-Complex.I) • p878_numberedSeries a b m (s+1) z) z := by
  have hu := tendstoUniformlyOn_tsum_nat hB hbound
  have hd := hasDerivAt_of_tendstoUniformlyOn
    (f := fun N w => p878_numberedShift a b m s 0 0 +
      ∑ k ∈ Finset.range N, p878_numberedShift a b m s (k+1) w)
    (g := p878_numberedSeries a b m s)
    Metric.isOpen_ball hu
    (Filter.Eventually.of_forall (fun N w _ => by
      have hh := HasDerivAt.fun_sum (u := Finset.range N)
        (fun k _ => p878_numberedShift_succ_deriv a b m s k w)
      exact hh.const_add _))
    (fun w hw => by
      have h := hs w hw
      have ht := ((summable_nat_add_iff 1).2 h).hasSum.tendsto_sum_nat
      have he : p878_numberedShift a b m s 0 0 = p878_numberedShift a b m s 0 w := by
        simp [p878_numberedShift]
      unfold p878_numberedSeries
      rw [h.tsum_eq_zero_add, ← he]
      exact tendsto_const_nhds.add ht) hz
  have he : (∑' k, (-Complex.I) • p878_numberedShift a b m (s+1) k z) =
      (-Complex.I) • p878_numberedSeries a b m (s+1) z :=
    (hs1.hasSum.const_smul (-Complex.I)).tsum_eq
  exact hd.congr_deriv he

theorem p878_moment_complex_deriv (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (m : ℕ) (ht : 3*C*‖(t:ℂ)‖ < 1)
    (hd : HasDerivAt (fun r : ℝ => p878_numberedSeries a b m 0 (r:ℂ))
      ((-Complex.I) • p878_numberedSeries a b m 1 (t:ℂ)) t) :
    HasDerivAt (fun r : ℝ => inner ℂ (p873_series a b (r:ℂ) 0)
      (p878_numberedSeries a b m 0 (r:ℂ)))
      (inner ℂ ((-Complex.I) • p873_series a b (t:ℂ) 1)
          (p878_numberedSeries a b m 0 (t:ℂ)) +
        inner ℂ (p873_series a b (t:ℂ) 0)
          ((-Complex.I) • p878_numberedSeries a b m 1 (t:ℂ))) t := by
  have h := (p874_series_deriv a b C hC ha hb (t:ℂ) ht 0).hasFDerivAt.restrictScalars ℝ
  have hreal := (h.comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
  have hu : HasDerivAt (fun r : ℝ => p873_series a b (r:ℂ) 0)
      ((-Complex.I) • p873_series a b (t:ℂ) 1) t := by
    simpa [Function.comp_def] using hreal
  exact HasDerivAt.inner ℂ hu hd

#print axioms p878_numberedShift_bound
#print axioms p878_numberedShift_succ_deriv
#print axioms p878_numberedSeries_deriv_of_majorant
#print axioms p878_moment_complex_deriv
end
end Lanzarini
