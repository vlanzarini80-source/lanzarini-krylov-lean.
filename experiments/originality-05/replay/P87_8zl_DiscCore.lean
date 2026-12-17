import P87_8zl_Data
import P87_8zk_Disc
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
namespace Lanzarini
noncomputable section
open scoped ENNReal Topology
open Filter

theorem p878zl_holo_series (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun r => |c r| *R^r)) :
    HasFPowerSeriesAt (p878zk_holo c) (FormalMultilinearSeries.ofScalars ℂ (fun k => (c k:ℂ))) 0 ∧
    ∀ z, AnalyticAt ℂ (p878zk_holo c) z := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => (c k:ℂ))
  have he : p.sum = p878zk_holo c := by
    funext w
    unfold FormalMultilinearSeries.sum p878zk_holo
    simp only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
  have hb (z : ℂ) : HasFPowerSeriesOnBall (p878zk_holo c) p 0 p.radius ∧ ENNReal.ofReal ‖z‖ < p.radius := by
    let R := ‖z‖+1
    have hR : 0 < R := by dsimp [R]; positivity
    let r : NNReal := ⟨R,hR.le⟩
    have hr : (r:ℝ≥0∞) ≤ p.radius :=
      p.le_radius_of_summable (r:=r) (by simpa only [p,r,FormalMultilinearSeries.ofScalars_norm,Complex.norm_real,Real.norm_eq_abs] using hc R hR.le)
    have hr0 : 0 < (r:ℝ≥0∞) := ENNReal.coe_pos.mpr (by exact_mod_cast hR)
    have h := p.hasFPowerSeriesOnBall (hr0.trans_le hr)
    rw [he] at h
    refine ⟨h,lt_of_lt_of_le ?_ hr⟩
    exact (ENNReal.ofReal_lt_coe_iff (b:=r) (norm_nonneg z)).mpr (by dsimp [r,R]; linarith)
  refine ⟨(hb 0).1.hasFPowerSeriesAt,?_⟩
  intro z
  apply (hb z).1.analyticOnNhd
  rw [EMetric.mem_ball,edist_dist,dist_zero_right]
  exact (hb z).2

-- Cauchy's integral formula, evaluated on R instead of 1:
-- |c_n| R^n ≤ sup on the radius-R circle.
theorem p878zl_cauchy_cell (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun r => |c r| *R^r))
    (R D : ℝ) (hR : 0 < R) (hD : 0 ≤ D)
    (h : ∀ z : ℂ, ‖z‖ ≤ R → ‖p878zk_holo c z‖ ≤ D) (n : ℕ) :
    |c n| *R^n ≤ D := by
  obtain ⟨hs,ha⟩ := p878zl_holo_series c hc
  have hd : Differentiable ℂ (p878zk_holo c) := fun z => (ha z).differentiableAt
  let r : NNReal := ⟨R,hR.le⟩
  have hca := (hd.hasFPowerSeriesOnBall 0 (R:=r) (by exact_mod_cast hR)).hasFPowerSeriesAt
  have he := hs.eq_formalMultilinearSeries hca
  have hf := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => (R:ℂ))) he
  dsimp only at hf
  rw [FormalMultilinearSeries.ofScalars_apply_eq,cauchyPowerSeries_apply] at hf
  have hbound : ∀ z ∈ Metric.sphere (0:ℂ) R,
      ‖(((R:ℂ)/(z-0))^n) • (z-0)⁻¹ • p878zk_holo c z‖ ≤ R⁻¹*D := by
    intro z hz
    have hz' : ‖z‖=R := by simpa [Metric.mem_sphere,dist_zero_right] using hz
    rw [sub_zero,norm_smul,norm_smul,norm_pow,norm_div,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,hz',div_self hR.ne',one_pow,one_mul]
    exact mul_le_mul_of_nonneg_left (h z hz'.le) (by positivity)
  have hi := circleIntegral.norm_integral_le_of_norm_le_const hR.le hbound
  have hh := congrArg norm hf
  change _ = _ at hh
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
      norm_smul,norm_inv,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,mul_one] at hh
  rw [hh]
  calc
    _ ≤ (2*Real.pi)⁻¹*(2*Real.pi*R*(R⁻¹*D)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = D := by field_simp [Real.pi_ne_zero,hR.ne']

theorem p878zl_channel_summable (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    (∀ R : ℝ, 0 ≤ R → Summable (fun r => |p878zl_dataK a b c d r| *R^r)) ∧
    (∀ R : ℝ, 0 ≤ R → Summable (fun r => |p878zl_dataQ a b c d r| *R^r)) := by
  constructor
  · intro R hR
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (p878zl_data_summable A β R hA hβ hR a b c d ha hc)
    intro r
    unfold p878zl_dataTerm
    gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
  · intro R hR
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (p878zl_data_summable A β R hA hβ hR a b c d ha hc)
    intro r
    unfold p878zl_dataTerm
    gcongr; exact le_add_of_nonneg_left (abs_nonneg _)

theorem p878zl_holo_le (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun r => |c r| *R^r))
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖p878zk_holo c z‖ ≤ ∑' r, |c r| *R^r := by
  have hnorm (r : ℕ) : ‖(c r:ℂ)*z^r‖ ≤ |c r| *R^r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    gcongr
  have hs := Summable.of_nonneg_of_le (fun r => norm_nonneg ((c r:ℂ)*z^r)) hnorm (hc R hR)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hnorm (hc R hR))

#print axioms p878zl_holo_series
#print axioms p878zl_cauchy_cell
#print axioms p878zl_channel_summable
#print axioms p878zl_holo_le
end
end Lanzarini
