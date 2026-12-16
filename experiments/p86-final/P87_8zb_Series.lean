import P87_8v_AnalyticIdentity
open scoped ENNReal
namespace Lanzarini
noncomputable section

theorem p878zb_series_deriv (f : ℝ → ℝ) (c : ℕ → ℝ)
    (hs : ∀ t : ℝ, HasSum (fun k : ℕ => c k*t^k) (f t)) (r : ℕ) :
    c r = iteratedDeriv r f 0 / (r.factorial:ℝ) := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hr : 1 ≤ p.radius := by
    have h := (hs 1).summable.norm
    simpa using p.le_radius_of_summable (r:=(1:NNReal))
      (by simpa [p,FormalMultilinearSeries.ofScalars_norm] using h)
  have he : p.sum = f := by
    funext t
    unfold FormalMultilinearSeries.sum
    simpa only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using (hs t).tsum_eq
  have hp := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).hasFPowerSeriesAt
  rw [he] at hp
  have eq := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  have h := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q r (fun _ => 1)) eq
  simpa [p,FormalMultilinearSeries.ofScalars_apply_eq] using h
#print axioms p878zb_series_deriv
end
end Lanzarini
