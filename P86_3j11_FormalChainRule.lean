import P86_3j10_FormalComposition
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative

namespace Lanzarini
noncomputable section
open PowerSeries

theorem p86_3j11_subst_trunc_coeff (f g : PowerSeries ℝ)
    (hg : PowerSeries.constantCoeff g = 0) (n k : ℕ) (hk : k < n) :
    PowerSeries.coeff k (f.subst g) =
      PowerSeries.coeff k ((PowerSeries.trunc n f : PowerSeries ℝ).subst g) := by
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hg
  let u : PowerSeries ℝ := PowerSeries.mk (fun i => PowerSeries.coeff (i+n) f)
  have hf : f = PowerSeries.X ^ n * u + (PowerSeries.trunc n f : PowerSeries ℝ) :=
    PowerSeries.eq_X_pow_mul_shift_add_trunc n f
  conv_lhs => rw [hf]
  rw [PowerSeries.subst_add hs, PowerSeries.subst_mul hs,
    PowerSeries.subst_pow hs, PowerSeries.subst_X hs, map_add]
  have hd : (PowerSeries.X : PowerSeries ℝ)^n ∣ g^n * u.subst g := by
    refine ⟨q^n * u.subst g, ?_⟩
    rw [hq, mul_pow, mul_assoc]
  rw [PowerSeries.X_pow_dvd_iff.mp hd k hk, zero_add]

theorem p86_3j11_derivative_subst_trunc_coeff (f g : PowerSeries ℝ)
    (hg : PowerSeries.constantCoeff g = 0) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative ℝ (f.subst g)) =
    PowerSeries.coeff n (PowerSeries.derivative ℝ
      ((PowerSeries.trunc (n+2) f : PowerSeries ℝ).subst g)) := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
    p86_3j11_subst_trunc_coeff f g hg (n+2) (n+1) (by omega)]

#print axioms p86_3j11_subst_trunc_coeff
#print axioms p86_3j11_derivative_subst_trunc_coeff
end
end Lanzarini
