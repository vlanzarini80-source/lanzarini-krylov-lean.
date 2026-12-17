import P87_8zr_ColumnCore
namespace Lanzarini
noncomputable section
open scoped BigOperators

-- A minimal copy of the exact Jacobi entry expression, not a new physics model.
-- The old-project definitional bridge remains a separate import check.
def p878zr_jacobi {N : ℕ} (a b : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => ((if i=j then a i else if i.val+1=j.val then b i
                else if j.val+1=i.val then b j else 0 : ℝ):ℂ)

theorem p878zr_jacobi_small_column {N : ℕ} (a b : Fin N → ℝ)
    (t : ℝ) (ha : ∀ i, |a i| ≤ t) (hb : ∀ i, |b i| ≤ 1) (j : Fin N) :
    ∑ i, ‖p878zr_jacobi a b i j‖ ≤ 2+t := by
  let L : Finset (Fin N) := Finset.univ.filter fun i => i.val+1=j.val
  let U : Finset (Fin N) := Finset.univ.filter fun i => j.val+1=i.val
  let S : Finset (Fin N) := {j} ∪ (L ∪ U)
  have hL : L.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp [L] at hx hy
    exact Fin.ext (by omega)
  have hU : U.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp [U] at hx hy
    exact Fin.ext (by omega)
  have hc : S.card ≤ 3 := by
    have hh := Finset.card_union_le ({j} : Finset (Fin N)) (L ∪ U)
    have hh' := Finset.card_union_le L U
    simp only [Finset.card_singleton] at hh
    change (({j} : Finset (Fin N)) ∪ (L ∪ U)).card ≤ 3
    omega
  apply p878zr_column_erased (p878zr_jacobi a b) j S t (by simp [S]) hc
  · simpa [p878zr_jacobi,Complex.norm_real,Real.norm_eq_abs] using ha j
  · intro i hi
    have hn : i ≠ j := (Finset.mem_erase.mp hi).1
    unfold p878zr_jacobi
    rw [Complex.norm_real,Real.norm_eq_abs]
    simp only [hn,if_false]
    split
    · exact hb i
    · split
      · exact hb j
      · norm_num
  · intro i hi
    simp [S,L,U] at hi
    simp [p878zr_jacobi,hi.1,hi.2.1,hi.2.2]

theorem p878zr_jacobi_small_power {N : ℕ} (a b : Fin N → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (ha : ∀ i, |a i| ≤ t) (hb : ∀ i, |b i| ≤ 1)
    (k : ℕ) (z : Fin N) :
    ∑ i, ‖((p878zr_jacobi a b)^k) i z‖ ≤ (2+t)^k :=
  p878zr_column_power_core _ _ (by linarith) (p878zr_jacobi_small_column a b t ha hb) k z

#print axioms p878zr_jacobi
#print axioms p878zr_jacobi_small_column
#print axioms p878zr_jacobi_small_power
end
end Lanzarini
