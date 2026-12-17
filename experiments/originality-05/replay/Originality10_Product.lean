import Originality09_Scalar
namespace Lanzarini.Originality10
noncomputable section

-- Each factor is in [0,1]. Product saturation is equivalent to simultaneous saturation.
theorem product_deficit_bounds (g c p s : ℝ)
    (hg : g∈Set.Icc (0:ℝ) 1) (hc : c∈Set.Icc (0:ℝ) 1)
    (hp : p∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) :
    (1-g)+(1-c)+(1-p)+(1-s) ≤ 4*(1-g*c*p*s) ∧
    1-g*c*p*s ≤ (1-g)+(1-c)+(1-p)+(1-s) := by
  have hgc0 : 0≤g*c := mul_nonneg hg.1 hc.1
  have hgcp0 : 0≤g*c*p := mul_nonneg hgc0 hp.1
  have hgc : g*c≤g := by simpa using mul_le_mul_of_nonneg_left hc.2 hg.1
  have hcg : g*c≤c := by simpa using mul_le_mul_of_nonneg_right hg.2 hc.1
  have hgcp : g*c*p≤g*c := by simpa using mul_le_mul_of_nonneg_left hp.2 hgc0
  have hp' : g*c*p≤p := by simpa using mul_le_mul_of_nonneg_right (hgc.trans hg.2) hp.1
  have hall : g*c*p*s≤g*c*p := by simpa using mul_le_mul_of_nonneg_left hs.2 hgcp0
  have hs' : g*c*p*s≤s := by simpa using mul_le_mul_of_nonneg_right (hp'.trans hp.2) hs.1
  constructor
  · linarith [hall.trans (hgcp.trans hgc),hall.trans (hgcp.trans hcg),hall.trans hp']
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hg.2) (sub_nonneg.mpr hc.2),
      mul_nonneg (sub_nonneg.mpr (hgc.trans hg.2)) (sub_nonneg.mpr hp.2),
      mul_nonneg (sub_nonneg.mpr (hp'.trans hp.2)) (sub_nonneg.mpr hs.2)]

#print axioms product_deficit_bounds
end
end Lanzarini.Originality10
