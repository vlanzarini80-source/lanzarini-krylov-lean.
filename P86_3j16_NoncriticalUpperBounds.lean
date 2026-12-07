import P86_3j15_CoherentAmplitudeConstruction

open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

theorem p86_3j16_upper_first_row_bound (N : ℕ) (b : Fin N → ℝ)
    (i j : Fin N) (r : ℕ) (hi : i.val = 1)
    (hj : r+2 < j.val) :
    p86_3i2_wedge N b i j 0 =O[𝓝 0] (fun t : ℝ => t^(r+5)) := by
  apply p86_3j3_taylor_tower (p86_3i2_wedge N b i j)
  · intro k t
    exact p86_3b_wedge_step N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) i j k t
  · intro k hk
    have he := p86_3b_wedge_iterated N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) i j k 0
    exact he.symm.trans (p86_3j_upper_first_row N b i j r k hi hj (by omega))

theorem p86_3j16_diagonal_wedge (N : ℕ) (b : Fin N → ℝ)
    (i : Fin N) (k : ℕ) (t : ℝ) :
    p86_3i2_wedge N b i i k t = 0 := by
  simp [p86_3i2_wedge, p86_3b_wedge]

#print axioms p86_3j16_upper_first_row_bound
#print axioms p86_3j16_diagonal_wedge
end
end Lanzarini
