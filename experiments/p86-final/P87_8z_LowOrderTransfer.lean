import P87_8z_RawPadding
open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

-- Transparent notation for the physical quotient (identical to p87_physical_D).
abbrev p878z_rawD (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) : ℝ :=
  1-(deriv (fun s : ℝ => krylovComplexityAt N a b s (fun j => if j=z then 1 else 0)) t)^2 /
    (4*b z^2*krylovVarianceAt N a b t (fun j => if j=z then 1 else 0))

theorem p878z_rawD_padding (N M : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val+1<N) :
    p878z_rawD (N+M) (p878z_padA a) (p878z_padB b) (Fin.castAdd M z) =
    p878z_rawD N a b z :=
  p878z_raw_deficit_padding N M a b z hz

-- Transport, without recomputing the original coefficient at the larger dimension.
theorem p878z_eq6_transfer (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val=0) (hN : 2≤N)
    (h : (fun t : ℝ => p878z_rawD (N+4) (p878z_padA a) (p878z_padB b) (Fin.castAdd 4 z) t -
      (p878z_padA a (⟨1,by omega⟩ : Fin (N+4)) - p878z_padA a (Fin.castAdd 4 z))^2/4*t^2)
      =O[𝓝[≠] 0] (fun t : ℝ => t^4)) :
    (fun t : ℝ => p878z_rawD N a b z t - (a ⟨1,by omega⟩-a z)^2/4*t^2)
      =O[𝓝[≠] 0] (fun t : ℝ => t^4) := by
  have h1 : (⟨1,by omega⟩ : Fin (N+4)) = Fin.castAdd 4 (⟨1,by omega⟩ : Fin N) := rfl
  rw [p878z_rawD_padding N 4 a b z (by omega),h1,p878z_padA_inside,p878z_padA_inside] at h
  exact h

theorem p878z_eq7_transfer (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val=0) (hN : 3≤N)
    (h : (fun t : ℝ => p878z_rawD (N+4) (p878z_padA a) (p878z_padB b) (Fin.castAdd 4 z) t -
      p878z_padB b (⟨1,by omega⟩ : Fin (N+4))^2 *
        (p878z_padA a (⟨2,by omega⟩ : Fin (N+4)) - p878z_padA a (Fin.castAdd 4 z))^2/36*t^4)
      =O[𝓝[≠] 0] (fun t : ℝ => t^6)) :
    (fun t : ℝ => p878z_rawD N a b z t - b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2/36*t^4)
      =O[𝓝[≠] 0] (fun t : ℝ => t^6) := by
  have h1 : (⟨1,by omega⟩ : Fin (N+4)) = Fin.castAdd 4 (⟨1,by omega⟩ : Fin N) := rfl
  have h2 : (⟨2,by omega⟩ : Fin (N+4)) = Fin.castAdd 4 (⟨2,by omega⟩ : Fin N) := rfl
  rw [p878z_rawD_padding N 4 a b z (by omega),h1,h2,
    p878z_padB_inside b _ (by simp; omega),p878z_padA_inside,p878z_padA_inside] at h
  exact h

#print axioms p878z_rawD_padding
#print axioms p878z_eq6_transfer
#print axioms p878z_eq7_transfer
end
end Lanzarini
