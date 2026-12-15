import P87_8_PhysicalMoments
open Filter Asymptotics
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

-- Generic iterated Leibniz rule in recursive form, retaining every term.
def p878_leibnizJet (F : ℕ → ℕ → ℝ → ℂ) : ℕ → ℕ → ℕ → ℝ → ℂ
  | 0, p, s, t => F p s t
  | q+1, p, s, t => p878_leibnizJet F q (p+1) s t +
      p878_leibnizJet F q p (s+1) t

theorem p878_leibnizJet_deriv (F : ℕ → ℕ → ℝ → ℂ) (t : ℝ)
    (h : ∀ p s, HasDerivAt (F p s) (F (p+1) s t + F p (s+1) t) t)
    (q p s : ℕ) :
    HasDerivAt (p878_leibnizJet F q p s)
      (p878_leibnizJet F (q+1) p s t) t := by
  induction q generalizing p s with
  | zero => exact h p s
  | succ q ih =>
    exact (ih (p+1) s).add (ih p (s+1))

def p878_realNumberedJet (a b : ℕ → ℝ) (m s : ℕ) (t : ℝ) : p871_L2 :=
  ((-Complex.I)^s) • p878_numberedSeries a b m s (t:ℂ)

theorem p878_realNumberedJet_deriv (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 ≤ R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (m s : ℕ) (t : ℝ) (ht : |t| < R) :
    HasDerivAt (p878_realNumberedJet a b m s)
      (p878_realNumberedJet a b m (s+1) t) t := by
  have ht' : ‖(t:ℂ)‖ < R := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have hc := p878_numberedSeries_deriv a b C R hC hR hCR ha hb m s (t:ℂ) ht'
  have hf := hc.hasFDerivAt.restrictScalars ℝ
  have hr := (hf.comp t Complex.ofRealCLM.hasFDerivAt).hasDerivAt
  have hv : HasDerivAt (fun r : ℝ => p878_numberedSeries a b m s (r:ℂ))
      ((-Complex.I) • p878_numberedSeries a b m (s+1) (t:ℂ)) t := by
    simpa [Function.comp_def] using hr
  have hh := hv.const_smul ((-Complex.I)^s)
  simpa only [p878_realNumberedJet,pow_succ,mul_smul] using hh

def p878_pairJet (a b : ℕ → ℝ) (j p s : ℕ) (t : ℝ) : ℂ :=
  inner ℂ (p878_realNumberedJet a b 0 p t) (p878_realNumberedJet a b j s t)

theorem p878_pairJet_deriv (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 ≤ R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (j p s : ℕ) (t : ℝ) (ht : |t| < R) :
    HasDerivAt (p878_pairJet a b j p s)
      (p878_pairJet a b j (p+1) s t + p878_pairJet a b j p (s+1) t) t := by
  have hu := p878_realNumberedJet_deriv a b C R hC hR hCR ha hb 0 p t ht
  have hv := p878_realNumberedJet_deriv a b C R hC hR hCR ha hb j s t ht
  simpa only [p878_pairJet,add_comm] using (HasDerivAt.inner ℂ hu hv)

def p878_physicalJet (a b : ℕ → ℝ) (j q : ℕ) (t : ℝ) : ℝ :=
  (p878_leibnizJet (p878_pairJet a b j) q 0 0 t).re

theorem p878_physicalJet_deriv (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 ≤ R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (j q : ℕ) (t : ℝ) (ht : |t| < R) :
    HasDerivAt (p878_physicalJet a b j q) (p878_physicalJet a b j (q+1) t) t := by
  have h := p878_leibnizJet_deriv (p878_pairJet a b j) t
    (fun p s => p878_pairJet_deriv a b C R hC hR hCR ha hb j p s t ht) q 0 0
  have hd := (Complex.reCLM.hasFDerivAt.comp t h.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def,p878_physicalJet] using hd

theorem p878_physicalJet_zero (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (j : ℕ) (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) :
    p878_physicalJet a b j 0 t = p877_moment a b j t := by
  simp only [p878_physicalJet,p878_leibnizJet,p878_pairJet,p878_realNumberedJet,
    pow_zero,one_smul]
  rw [p878_numberedZero_eq a b C hC ha hb (t:ℂ) ht,
    p878_moment_inner_eq a b C hC ha hb t ht j]
  rfl

-- Local equality of iterated derivatives, by induction on arbitrary q.
theorem p878_moment_iteratedDeriv (a b : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 ≤ R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (j q : ℕ) (t : ℝ) (ht : |t| < R) :
    iteratedDeriv q (p877_moment a b j) t = p878_physicalJet a b j q t := by
  induction q generalizing t with
  | zero =>
    rw [iteratedDeriv_zero]
    symm
    apply p878_physicalJet_zero a b C hC ha hb j t
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (mul_lt_mul_of_pos_left ht (by positivity : 0 < 3*C)).trans hCR
  | succ q ih =>
    rw [iteratedDeriv_succ]
    have hd := p878_physicalJet_deriv a b C R hC hR hCR ha hb j q t ht
    have hh : HasDerivAt (iteratedDeriv q (p877_moment a b j))
        (p878_physicalJet a b j (q+1) t) t := by
      apply hd.congr_of_eventuallyEq
      have hn : Metric.ball (0:ℝ) R ∈ 𝓝 t :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using ht)
      filter_upwards [hn] with r hr
      have hrt : |r| < R := by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using hr
      exact (ih r hrt).symm
    exact hh.deriv

#print axioms p878_leibnizJet_deriv
#print axioms p878_realNumberedJet_deriv
#print axioms p878_pairJet_deriv
#print axioms p878_physicalJet_deriv
#print axioms p878_physicalJet_zero
#print axioms p878_moment_iteratedDeriv
end
end Lanzarini
