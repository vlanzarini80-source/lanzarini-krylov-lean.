import Mathlib
namespace Lanzarini.Originality05C
open MeasureTheory intervalIntegral Set
noncomputable section

theorem integrated_pivot (d : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hd : Continuous d) (hp : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ d t) :
    0 < ∫ t in (0:ℝ)..1, d t := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (continuous_const.intervalIntegrable 0 1) (hd.intervalIntegrable 0 1) hp
  simp at h
  linarith

theorem integrated_ratio_bound (f d : ℝ → ℝ) (δ C : ℝ) (hδ : 0 < δ)
    (hf : Continuous f) (hd : Continuous d)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, δ ≤ d t)
    (h : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ C * d t) :
    |(∫ t in (0:ℝ)..1, f t) / (∫ t in (0:ℝ)..1, d t)| ≤ C := by
  have hpos := integrated_pivot d δ hδ hd hp
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hcont : Continuous (fun t => C*d t) := continuous_const.mul hd
  have hu := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1)
    (fun t ht => (le_abs_self (f t)).trans (h t ht))
  have hl := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (hf.neg.intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1)
    (fun t ht => (neg_le_abs (f t)).trans (h t ht))
  rw [intervalIntegral.integral_const_mul] at hu hl
  rw [intervalIntegral.integral_neg] at hl
  exact abs_le.mpr ⟨by linarith, hu⟩

theorem segment_secant (n : ℕ) (F : ℝ → ℝ) (J : Fin n → ℝ → ℝ)
    (Δ : Fin n → ℝ)
    (hJ : ∀ j, Continuous (J j))
    (hF : ∀ t, HasDerivAt F (∑ j, J j t * Δ j) t) :
    F 1 - F 0 = ∑ j, (∫ t in (0:ℝ)..1, J j t) * Δ j := by
  have hc : Continuous (fun t => ∑ j, J j t * Δ j) :=
    continuous_finset_sum _ (fun j _ => (hJ j).mul continuous_const)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (hc.intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_mul_const]
  · intro j hj
    exact ((hJ j).mul continuous_const).intervalIntegrable 0 1

#print axioms integrated_pivot
#print axioms integrated_ratio_bound
#print axioms segment_secant
end
end Lanzarini.Originality05C
