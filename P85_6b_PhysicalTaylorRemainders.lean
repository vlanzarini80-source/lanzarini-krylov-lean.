import P85_6a_PhysicalOddJetCancellation
import P85_5c_PhysicalVarianceLimit
import P85_5d_PhysicalEighthOrderDeficitLimit

open Filter Set Asymptotics
open scoped Topology

namespace Lanzarini

theorem p85_6b_taylor_two_orders (g : ℝ → ℝ) (n : ℕ)
    (hg : ContDiff ℝ (↑(n+2)) g)
    (hz : ∀ k < n, iteratedDeriv k g 0 = 0)
    (ho : iteratedDeriv (n+1) g 0 = 0) :
    (fun t : ℝ => g t - (iteratedDeriv n g 0 / (Nat.factorial n : ℝ)) * t^n)
      =O[𝓝 (0 : ℝ)] (fun t : ℝ => t^(n+2)) := by
  have ht := taylor_isLittleO (f := g) (n := n+2)
    (s := Set.univ) (x₀ := (0 : ℝ)) convex_univ (Set.mem_univ _) hg.contDiffOn
  have hpoly (t : ℝ) :
      taylorWithinEval g (n+2) Set.univ 0 t =
        (iteratedDeriv n g 0 / (Nat.factorial n : ℝ)) * t^n +
        (iteratedDeriv (n+2) g 0 / (Nat.factorial (n+2) : ℝ)) * t^(n+2) := by
    rw [show n+2 = (n+1)+1 by omega, taylorWithinEval_succ,
      taylorWithinEval_succ, p85_5b_taylor_single_term g n hz]
    simp only [iteratedDerivWithin_univ, ho, smul_eq_mul, mul_zero, add_zero, sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hrem :
      (fun t : ℝ => g t - taylorWithinEval g (n+2) Set.univ 0 t)
        =O[𝓝 (0 : ℝ)] (fun t : ℝ => t^(n+2)) := by
    simpa only [nhdsWithin_univ, sub_zero] using ht.isBigO
  have hterm := isBigO_const_mul_self
    (iteratedDeriv (n+2) g 0 / (Nat.factorial (n+2) : ℝ))
    (fun t : ℝ => t^(n+2)) (𝓝 (0 : ℝ))
  apply (hrem.add hterm).congr_left
  intro t
  rw [hpoly]
  ring

theorem p85_6b_variance_remainder (p q r d e f : ℝ) :
    (fun t : ℝ => p84_4c1_V p q r d e f t - p^2*t^2)
      =O[𝓝 (0 : ℝ)] (fun t : ℝ => t^4) := by
  have h := p85_6b_taylor_two_orders (p84_4c1_V p q r d e f) 2
    (p85_5a_V_contDiff p q r d e f 4)
    (p85_5c_variance_lower_zeros p q r d e f)
    (p85_6a_V_odd p q r d e f 3 (by decide) (by decide))
  rw [p85_5c_variance_second] at h
  have hc : (2*p^2)/(Nat.factorial 2 : ℝ) = p^2 := by
    norm_num [Nat.factorial] <;> ring
  rw [hc] at h
  exact h

theorem p85_6b_deficit_remainder (p q r delta : ℝ) :
    (fun t : ℝ => p84_4c2_D p q r 0 0 delta t -
      (p^4*q^2*(4*(r^2-3*q^2+3*p^2)^2+r^2*delta^2)/144)*t^8)
      =O[𝓝 (0 : ℝ)] (fun t : ℝ => t^10) := by
  have h := p85_6b_taylor_two_orders (p84_4c2_D p q r 0 0 delta) 8
    (p85_5a_F_contDiff p q r 0 0 delta 10)
    (p85_5d_deficit_lower_zeros p q r delta)
    (p85_6a_F_ninth p q r 0 0 delta)
  rw [f2_eighth_coefficient] at h
  exact h

#print axioms p85_6b_taylor_two_orders
#print axioms p85_6b_variance_remainder
#print axioms p85_6b_deficit_remainder

end Lanzarini
