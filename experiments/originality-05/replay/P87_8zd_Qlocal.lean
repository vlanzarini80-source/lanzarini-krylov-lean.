import P87_8zd_Leading
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

-- Extra central H factor: no edge strictly beyond depth m can
-- affect the raw (or zero-gauge) coefficient through degree 2m.
theorem p878zd_T_local (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : p878zd_Banded A) (hB : p878zd_Banded B)
    (m : ℕ) (hAB : p878zd_Prefix A B (m+1))
    (z i j : Fin N) (hz : z.val=0) (k l : ℕ) (hkl : k+l ≤ 2*m) :
    p878zb_T A z i j k l = p878zb_T B z i j k l := by
  by_cases hk : k < i.val
  · simp [p878zb_T,p878zb_band A hA z i hz k hk,p878zb_band B hB z i hz k hk]
  by_cases hl : l < j.val
  · simp [p878zb_T,p878zb_band A hA z j hz l hl,p878zb_band B hB z j hz l hl]
  by_cases hn : i.val > j.val+1 ∨ j.val > i.val+1
  · simp [p878zb_T,hA i j hn,hB i j hn]
  have hi : i.val < m+1 := by omega
  have hj : j.val < m+1 := by omega
  simp only [p878zb_T,hAB i j hi hj,
    p878zd_prefix_power A B hA hB (m+1) hAB z hz k i (by omega),
    p878zd_prefix_power A B hA hB (m+1) hAB z hz l j (by omega)]

theorem p878zd_Q_edge_local (a b d : Fin N → ℝ) (m r : ℕ)
    (hb : ∀ i, i.val < m → b i=d i) (z : Fin N) (hz : z.val=0) (hr : r ≤ 2*m) :
    p878za_scalarTaylorCoefficient N a b z r = p878za_scalarTaylorCoefficient N a d z r := by
  unfold p878za_scalarTaylorCoefficient
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := p878zd_T_local (jacobiComplex N a b) (jacobiComplex N a d)
    (p878za_jacobiComplex_band N a b) (p878za_jacobiComplex_band N a d)
    m (p878zd_jacobi_prefix a a b d (m+1) (by intros; rfl) (by intro i hi; exact hb i (by omega)))
    z i j hz k (r-k) (by have := Finset.mem_range.mp hk; omega)
  rw [←p878zb_T,←p878zb_T,h]

theorem p878zd_Q_local_leading (a c b d : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val < m → b i=d i)
    (z u : Fin N) (hz : z.val=0) (hu : u.val=m) :
    (iteratedDeriv (2*m) (p878zb_Q N a b z) 0 - iteratedDeriv (2*m) (p878zb_Q N c d z) 0)/((2*m).factorial:ℝ) =
    -((a u-c u)*(p878zb_B b m)^2)/(2*(2*(m:ℝ)-1)*(m.factorial:ℝ)^2) := by
  have ht := p878zb_leading a c b m hm ha z u hz hu
  rw [sub_div,←p878zb_Q_deriv,←p878zb_Q_deriv,
    p878zd_Q_edge_local c d b m (2*m) (by intro i hi; exact (hb i hi).symm) z hz le_rfl,
    p878zb_Q_deriv,p878zb_Q_deriv,←sub_div]
  exact ht

#print axioms p878zd_T_local
#print axioms p878zd_Q_edge_local
#print axioms p878zd_Q_local_leading
end
end Lanzarini
