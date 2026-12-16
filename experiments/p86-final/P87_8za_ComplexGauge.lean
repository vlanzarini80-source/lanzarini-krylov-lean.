import P87_8za_GaugeSeries
import P87_8w_ManuscriptDeficit
open Filter
open scoped BigOperators Topology
namespace Lanzarini
noncomputable section

-- In the actual holomorphic product, the two phase factors cancel
-- exactly; no inappropriate complex absolute square is used.
theorem p878za_gauge_productMoment (a b : ℕ → ℝ) (d C : ℝ)
    (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (j : ℕ) (z : ℂ)
    (hz : 3*(C+|d|)*‖z‖ < 1) :
    p878w_productMoment (fun n => a n+d) b j z = p878w_productMoment a b j z := by
  have hz' : 3*(C+|d|)*‖-z‖ < 1 := by simpa using hz
  have hphase : Complex.exp (-Complex.I*(-z)*(d:ℂ)) *
      Complex.exp (-Complex.I*z*(d:ℂ)) = 1 := by
    rw [← Complex.exp_add]
    rw [show -Complex.I*(-z)*(d:ℂ) + -Complex.I*z*(d:ℂ) = 0 by ring]
    simp
  unfold p878w_productMoment
  apply tsum_congr
  intro n
  rw [p878za_gauge_series a b d C hC ha hb (-z) hz' n,
    p878za_gauge_series a b d C hC ha hb z hz n]
  calc
    _ = ((n:ℂ)^j*p873_series a b (-z) 0 n*p873_series a b z 0 n) *
        (Complex.exp (-Complex.I*(-z)*(d:ℂ))*Complex.exp (-Complex.I*z*(d:ℂ))) := by ring
    _ = _ := by rw [hphase,mul_one]

-- The raw holomorphic quotient agrees as a germ on the full common
-- neighbourhood; its totalized value is not the removable value at zero.
theorem p878za_gauge_productDeficit (a b : ℕ → ℝ) (d C : ℝ)
    (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    p878w_productDeficit (fun n => a n+d) b =ᶠ[𝓝 0] p878w_productDeficit a b := by
  let I : Set ℂ := {z | 3*(C+|d|)*‖z‖ < 1}
  have ho : IsOpen I := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have hzero : (0:ℂ) ∈ I := by simp [I]
  filter_upwards [ho.mem_nhds hzero] with z hz
  have hk : p878w_productMoment (fun n => a n+d) b 1 =ᶠ[𝓝 z] p878w_productMoment a b 1 := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact p878za_gauge_productMoment a b d C hC ha hb 1 w hw
  unfold p878w_productDeficit p878w_productVariance
  rw [hk.deriv_eq, p878za_gauge_productMoment a b d C hC ha hb 2 z hz,
    p878za_gauge_productMoment a b d C hC ha hb 1 z hz]

#print axioms p878za_gauge_productMoment
#print axioms p878za_gauge_productDeficit
end
end Lanzarini
