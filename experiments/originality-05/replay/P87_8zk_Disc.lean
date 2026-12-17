import P87_8zk_AnalyticNorm
namespace Lanzarini
noncomputable section
open scoped ENNReal Topology

def p878zk_holo (c : ℕ → ℝ) (z : ℂ) : ℂ := ∑' r : ℕ, (c r:ℂ)*z^r

theorem p878zk_coeff_summable (c : ℕ → ℝ)
    (hc : ∀ r, |c r| ≤ (r:ℝ)*6^r/(r.factorial:ℝ))
    (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun r : ℕ => |c r| *R^r) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (p878zk_majorant_summable R)
  intro r
  calc
    _ ≤ ((r:ℝ)*6^r/(r.factorial:ℝ))*R^r := mul_le_mul_of_nonneg_right (hc r) (by positivity)
    _ = (r:ℝ)*(6*R)^r/(r.factorial:ℝ) := by rw [mul_pow]; ring
    _ ≤ _ := by
      have hh : p878zk_majorant R r = 4*((r:ℝ)*(6*R)^r/(r.factorial:ℝ)) := by unfold p878zk_majorant; ring
      rw [hh]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem p878zk_holo_summable (c : ℕ → ℝ)
    (hc : ∀ r, |c r| ≤ (r:ℝ)*6^r/(r.factorial:ℝ)) (z : ℂ) :
    Summable (fun r : ℕ => (c r:ℂ)*z^r) := by
  apply (p878zk_coeff_summable c hc ‖z‖ (norm_nonneg _)).of_norm_bounded
  intro r
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]

-- Entire analytic Taylor extension (not an assumption of convergence
-- outside the local radius from Proposition 10.1).
theorem p878zk_holo_entire (c : ℕ → ℝ)
    (hc : ∀ r, |c r| ≤ (r:ℝ)*6^r/(r.factorial:ℝ)) (z : ℂ) :
    AnalyticAt ℂ (p878zk_holo c) z := by
  let R := ‖z‖+1
  have hR : 0 < R := by dsimp [R]; positivity
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => (c k:ℂ))
  let r : NNReal := ⟨R,hR.le⟩
  have hs := p878zk_coeff_summable c hc R hR.le
  have hr : (r:ℝ≥0∞) ≤ p.radius :=
    p.le_radius_of_summable (r:=r) (by simpa only [p,r,FormalMultilinearSeries.ofScalars_norm,Complex.norm_real,Real.norm_eq_abs] using hs)
  have hr0 : 0 < (r:ℝ≥0∞) := ENNReal.coe_pos.mpr (by exact_mod_cast hR)
  have hp := p.hasFPowerSeriesOnBall (hr0.trans_le hr)
  have he : p.sum = p878zk_holo c := by
    funext w
    unfold FormalMultilinearSeries.sum p878zk_holo
    simp only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
  rw [←he]
  apply hp.analyticOnNhd
  rw [EMetric.mem_ball,edist_dist,dist_zero_right]
  exact ((ENNReal.ofReal_lt_coe_iff (b:=r) (norm_nonneg z)).mpr (by dsimp [r,R]; linarith)).trans_le hr

theorem p878zk_holo_physical_real (a : ℕ → ℝ) (h0 : a 0=0)
    (ha : ∀ n, |a n| ≤ 1) (t : ℝ) (ht : 3*|t| < 1) :
    p878zk_holo (p878ze_KCoeff a p878zk_edges) (t:ℂ) = (p878ze_K a p878zk_edges t:ℂ) ∧
    p878zk_holo (p878ze_QCoeff a p878zk_edges) (t:ℂ) = (p878ze_Q a p878zk_edges t:ℂ) := by
  have hag (n : ℕ) : |a n| ≤ (1:ℝ)*((n:ℝ)+1) := by
    apply (ha n).trans
    have hn : (0:ℝ) ≤ n := by positivity
    linarith
  have hbg (n : ℕ) : |p878zk_edges n| ≤ (1:ℝ)*((n:ℝ)+1) := by simp [p878zk_edges]
  obtain ⟨hk,hq⟩ := p878ze_KQ_hasSum a p878zk_edges 1 zero_lt_one hag hbg t (by simpa [Complex.norm_real,Real.norm_eq_abs] using ht)
  constructor
  · have hs := Complex.ofRealCLM.hasSum hk
    simpa only [p878zk_holo,Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_pow] using hs.tsum_eq
  · have hs := Complex.ofRealCLM.hasSum hq
    simpa only [p878zk_holo,Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_pow] using hs.tsum_eq

theorem p878zk_holo_difference_le (c d : ℕ → ℝ)
    (hc : ∀ r, |c r| ≤ (r:ℝ)*6^r/(r.factorial:ℝ))
    (hd : ∀ r, |d r| ≤ (r:ℝ)*6^r/(r.factorial:ℝ))
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R)
    (E : ℕ → ℝ) (hE : Summable E) (he : ∀ r, |c r-d r| *R^r ≤ E r) :
    ‖p878zk_holo c z-p878zk_holo d z‖ ≤ ∑' r, E r := by
  have hb (r : ℕ) : ‖((c r-d r:ℝ):ℂ)*z^r‖ ≤ E r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (abs_nonneg _)).trans (he r)
  have hs := Summable.of_nonneg_of_le (fun r => norm_nonneg (((c r-d r:ℝ):ℂ)*z^r)) hb hE
  unfold p878zk_holo
  rw [←(p878zk_holo_summable c hc z).tsum_sub (p878zk_holo_summable d hd z)]
  simp only [←sub_mul,←Complex.ofReal_sub]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb hE)

-- Uniform convergence of both holomorphic physical Taylor extensions
-- on every fixed closed disk, with parameter distance identically one.
theorem p878zk_inverse_discontinuous_disc (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧
      (∀ z : ℂ, ‖z‖ ≤ R →
        ‖p878zk_holo (p878ze_KCoeff (p878zk_bump m) p878zk_edges) z-
          p878zk_holo (p878ze_KCoeff p878zk_flat p878zk_edges) z‖+
        ‖p878zk_holo (p878ze_QCoeff (p878zk_bump m) p878zk_edges) z-
          p878zk_holo (p878ze_QCoeff p878zk_flat p878zk_edges) z‖ < ε) ∧
      (∀ n, |p878zk_bump m n-p878zk_flat n| ≤ 1) ∧
      |p878zk_bump m m-p878zk_flat m| = 1 := by
  obtain ⟨m,hm,hd,hp⟩ := p878zk_inverse_discontinuous_l1 R hR (ε/2) (by positivity)
  refine ⟨m,hm,?_,hp⟩
  intro z hz
  have hb (r : ℕ) := p878zk_semi_coeff_bound (p878zk_bump m) (p878zk_bump_gauge m hm) (p878zk_bump_bound m) r
  have hf (r : ℕ) := p878zk_semi_coeff_bound p878zk_flat rfl (by intro n; simp [p878zk_flat]) r
  let E (r : ℕ) := (|p878zk_deltaK m r|+|p878zk_deltaQ m r|)*R^r
  have hE : Summable E := p878zk_distance_summable R hR.le m hm
  have hK := p878zk_holo_difference_le _ _ (fun r => (hb r).1) (fun r => (hf r).1) R hR.le z hz E hE
    (fun r => by dsimp [E,p878zk_deltaK,p878zk_deltaQ]; gcongr; exact le_add_of_nonneg_right (abs_nonneg _))
  have hQ := p878zk_holo_difference_le _ _ (fun r => (hb r).2) (fun r => (hf r).2) R hR.le z hz E hE
    (fun r => by dsimp [E,p878zk_deltaK,p878zk_deltaQ]; gcongr; exact le_add_of_nonneg_left (abs_nonneg _))
  change _ ≤ p878zk_distance R m at hK hQ
  linarith

#print axioms p878zk_coeff_summable
#print axioms p878zk_holo_summable
#print axioms p878zk_holo_entire
#print axioms p878zk_holo_physical_real
#print axioms p878zk_holo_difference_le
#print axioms p878zk_inverse_discontinuous_disc
end
end Lanzarini
