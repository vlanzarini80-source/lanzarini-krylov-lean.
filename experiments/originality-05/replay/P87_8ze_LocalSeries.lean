import Mathlib
open Filter
open scoped ENNReal Topology
namespace Lanzarini
noncomputable section

-- A local convergent power series, not an entire series, suffices for the
-- analytic germ and for identifying every Taylor coefficient.
theorem p878ze_local_hasFPowerSeries (f : ℝ → ℝ) (c : ℕ → ℝ) (R : ℝ)
    (hR : 0 < R) (hs : ∀ t : ℝ, |t| ≤ R → HasSum (fun k : ℕ => c k*t^k) (f t)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  let r : NNReal := ⟨R,hR.le⟩
  have hnorm := (hs R (by rw [abs_of_pos hR])).summable.norm
  have hr : (r:ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable (r:=r)
    simpa [p,r,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_pos hR] using hnorm
  have hr0 : 0 < (r:ℝ≥0∞) := ENNReal.coe_pos.mpr (by exact_mod_cast hR)
  have hp := (p.hasFPowerSeriesOnBall (hr0.trans_le hr)).hasFPowerSeriesAt
  apply hp.congr
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hR] with t ht
  have ht' : |t| ≤ R := le_of_lt (by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using ht)
  unfold FormalMultilinearSeries.sum
  simpa only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using (hs t ht').tsum_eq

theorem p878ze_local_jet (f : ℝ → ℝ) (c : ℕ → ℝ) (R : ℝ)
    (hR : 0 < R) (hs : ∀ t : ℝ, |t| ≤ R → HasSum (fun k : ℕ => c k*t^k) (f t)) (r : ℕ) :
    c r = iteratedDeriv r f 0/(r.factorial:ℝ) := by
  have hp := p878ze_local_hasFPowerSeries f c R hR hs
  have eq := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  have h := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q r (fun _ => 1)) eq
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using h

#print axioms p878ze_local_hasFPowerSeries
#print axioms p878ze_local_jet
end
end Lanzarini
