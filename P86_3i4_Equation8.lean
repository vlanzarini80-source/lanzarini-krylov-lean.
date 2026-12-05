import P86_3i3b_PhysicalBilateralTaylor

open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

theorem p86_3i4_equation8 (N : ℕ) (b : Fin N → ℝ) (i j : Fin N)
    (r : ℕ) (hi : i.val = 1) (hj : j.val = r+2)
    (h : ∀ l < r, p86_3i2_omega N b l = 0) :
    (fun t : ℝ => p86_3i2_wedge N b i j 0 t -
      ((-Complex.I)^(r+3) *
        (-2 * (p86_3c_edge N b 0 : ℂ) *
          (p86_3c_B (p86_3c_edge N b) (r+2) : ℂ) *
          (p86_3i2_omega N b r : ℂ)) /
        ((r+4).factorial : ℂ)) * (t : ℂ)^(r+4))
      =O[𝓝 0] (fun t : ℝ => t^(r+6)) := by
  have hr := p86_3i3b_bilateral N b i j r hi hj
  rw [p86_3i2_critical_coefficient N b i j r hi hj h] at hr
  exact hr

#print axioms p86_3i4_equation8
end
end Lanzarini
