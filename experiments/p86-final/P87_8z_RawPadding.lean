import P87_8z_PhysicalPaddingCore
open scoped Topology
namespace Lanzarini
noncomputable section

-- Exact equality of the original physical quotient, not just of its Taylor jet.
theorem p878z_raw_deficit_padding (N M : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val+1<N) :
    (fun t : ℝ => 1-(deriv (fun s : ℝ => krylovComplexityAt (N+M)
        (p878z_padA a) (p878z_padB b) s
        (fun j => if j=Fin.castAdd M z then 1 else 0)) t)^2 /
      (4*(p878z_padB b (Fin.castAdd M z))^2*krylovVarianceAt (N+M)
        (p878z_padA a) (p878z_padB b) t (fun j => if j=Fin.castAdd M z then 1 else 0))) =
    (fun t : ℝ => 1-(deriv (fun s : ℝ => krylovComplexityAt N a b s
        (fun j => if j=z then 1 else 0)) t)^2 /
      (4*(b z)^2*krylovVarianceAt N a b t (fun j => if j=z then 1 else 0))) := by
  rw [p878z_complexity_padding N M a b z, p878z_padB_inside b z hz]
  funext t
  rw [congrFun (p878z_variance_padding N M a b z) t]

#print axioms p878z_raw_deficit_padding
end
end Lanzarini
