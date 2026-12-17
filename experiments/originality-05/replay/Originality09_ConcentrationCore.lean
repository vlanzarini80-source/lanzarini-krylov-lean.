import Originality09_Scalar
namespace Lanzarini.Originality09
noncomputable section

-- Two entries of a nonnegative unit-mass analytic datum cannot carry
-- comparable weighted inverse gaps when one already saturates the envelope.
theorem two_coordinate_budget (L z e c d x y : ℝ)
    (hL : 0 ≤ L) (hcd : c+d ≤ 1)
    (hx : x ≤ L*z^2*c+e) (hy : y ≤ L*z^2*d+e) :
    x+y ≤ L*z^2+2*e := by
  have hh := mul_le_mul_of_nonneg_left hcd (show 0≤L*z^2 by positivity)
  nlinarith only [hh,hx,hy]

theorem near_saturation_other_coordinate (L z e c d x y δ : ℝ)
    (hL : 0 ≤ L) (hcd : c+d ≤ 1)
    (hx : x ≤ L*z^2*c+e) (hy : y ≤ L*z^2*d+e)
    (hnear : L-δ ≤ x) :
    y ≤ L*(z^2-1)+2*e+δ := by
  have hh := two_coordinate_budget L z e c d x y hL hcd hx hy
  linarith

theorem near_saturation_missing_mass (L z e c x δ : ℝ)
    (hL : 0 < L) (hz : 1 ≤ z) (hc : 0 ≤ c)
    (hx : x ≤ L*z^2*c+e) (hnear : L-δ ≤ x) :
    L*(1-c) ≤ L*(z^2-1)*c+e+δ := by
  nlinarith only [hx,hnear]

#print axioms two_coordinate_budget
#print axioms near_saturation_other_coordinate
#print axioms near_saturation_missing_mass
end
end Lanzarini.Originality09
