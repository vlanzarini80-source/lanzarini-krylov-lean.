import Originality09_Scalar
import Mathlib.Topology.Algebra.Order.LiminfLimsup
namespace Lanzarini.Originality10
open Filter Originality07
open scoped Topology
noncomputable section

def criticalScaleScalar (β R : ℝ) : ℝ := β*(β*R)^2/Real.exp 2
def gainFactorScalar (β R : ℝ) (n : ℕ) : ℝ :=
  (β*R-1)^2*scalarGain β R n/(2*β*criticalScaleScalar β R)

def criticalDepth (β R : ℝ) (n : ℕ) : ℝ :=
  ((n:ℝ)+1)*(β*R-1)/(β*R)

theorem gainFactor_formula (β R : ℝ) (hβ : 0<β) (hR : 1<β*R) (n : ℕ) :
    gainFactorScalar β R n = (criticalDepth β R n^2-criticalDepth β R n*((β*R-1)/(β*R))/2)*
      Real.exp (2-2*((n:ℝ)+1)*Real.log (β*R)) := by
  let z := β*R
  have hz : 0<z := by dsimp [z]; linarith
  have he : z^(2*(n+1))=Real.exp (2*((n:ℝ)+1)*Real.log z) := by
    rw [←Real.exp_log hz,←Real.exp_nat_mul]
    congr 1
    push_cast
    simp only [Real.log_exp]
  have hx : Real.exp (2-2*((n:ℝ)+1)*Real.log z)=Real.exp 2/z^(2*(n+1)) := by
    rw [Real.exp_sub,he]
  change _ = _ * Real.exp (2-2*((n:ℝ)+1)*Real.log z)
  rw [hx]
  unfold gainFactorScalar criticalScaleScalar criticalDepth scalarGain
  dsimp [z] at *
  field_simp [hβ.ne',hz.ne'] <;> ring

theorem critical_depth_gain_limit (β : ℝ) (hβ : 0<β) (R : ℕ→ℝ) (n : ℕ→ℕ)
    (hR : ∀ i, 1<β*R i)
    (hz : Tendsto (fun i => β*R i) atTop (𝓝 1))
    (ht : Tendsto (fun i => criticalDepth β (R i) (n i)) atTop (𝓝 1)) :
    Tendsto (fun i => gainFactorScalar β (R i) (n i)) atTop (𝓝 1) := by
  have hloglo (i : ℕ) : criticalDepth β (R i) (n i) ≤ ((n i:ℝ)+1)*Real.log (β*R i) := by
    have hu : 0<β*R i-1 := by linarith [hR i]
    have hh := log_lower_critical (β*R i-1) hu
    rw [show 1+(β*R i-1)=β*R i by ring] at hh
    unfold criticalDepth
    convert mul_le_mul_of_nonneg_left hh (show 0≤(n i:ℝ)+1 by positivity) using 1 <;> ring
  have hloghi (i : ℕ) : ((n i:ℝ)+1)*Real.log (β*R i) ≤ criticalDepth β (R i) (n i)*(β*R i) := by
    have hz0 : 0<β*R i := by linarith [hR i]
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz0) (show 0≤(n i:ℝ)+1 by positivity)
    unfold criticalDepth
    convert hh using 1
    have hRi : R i ≠ 0 := by intro hh; rw [hh,mul_zero] at hz0; linarith
    field_simp [hz0.ne',hβ.ne',hRi] <;> ring
  have hh : Tendsto (fun i => criticalDepth β (R i) (n i)*(β*R i)) atTop (𝓝 1) := by simpa using ht.mul hz
  have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le ht hh hloglo hloghi
  have hr : Tendsto (fun i => (β*R i-1)/(β*R i)) atTop (𝓝 0) := by
    simpa using (hz.sub_const 1).div hz (by norm_num : (1:ℝ)≠0)
  have he : Tendsto (fun i => 2-2*(((n i:ℝ)+1)*Real.log (β*R i))) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    simpa using hc.sub (hl.const_mul (2:ℝ))
  have hnum : Tendsto (fun i => criticalDepth β (R i) (n i)^2-
      criticalDepth β (R i) (n i)*((β*R i-1)/(β*R i))/2) atTop (𝓝 1) := by
    simpa using (ht.pow 2).sub ((ht.mul hr).div_const 2)
  have hfinal := hnum.mul (Real.continuous_exp.continuousAt.tendsto.comp he)
  have hex : ∀ i, gainFactorScalar β (R i) (n i) =
      (criticalDepth β (R i) (n i)^2-criticalDepth β (R i) (n i)*((β*R i-1)/(β*R i))/2)*
      Real.exp (2-2*((n i:ℝ)+1)*Real.log (β*R i)) :=
    fun i => gainFactor_formula β (R i) hβ (hR i) (n i)
  simpa only [hex,Real.exp_zero,mul_one,mul_assoc] using hfinal

#print axioms gainFactor_formula
#print axioms critical_depth_gain_limit
end
end Lanzarini.Originality10
