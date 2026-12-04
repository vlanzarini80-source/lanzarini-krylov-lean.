import P86_2_ArbitraryFiniteJacobiLocality
import P86_1_ArbitraryFiniteVarianceJets

namespace Lanzarini

theorem p86_3_power_recurrence (N : ℕ) (a b : Fin N → ℝ)
    (k : ℕ) (i z : Fin N) :
    (jacobiComplex N a b ^ (k+1)) i z =
      ∑ j : Fin N, jacobiComplex N a b i j *
        (jacobiComplex N a b ^ k) j z := by
  rw [pow_succ', Matrix.mul_apply]

theorem p86_3_physical_jet_recurrence (N : ℕ) (a b : Fin N → ℝ)
    (k : ℕ) (i z : Fin N) :
    iteratedDeriv (k+1) (fun t : ℝ => jacobiState N a b t
      (fun j => if j = z then 1 else 0) i) 0 =
      ∑ j : Fin N, (((-Complex.I) • jacobiComplex N a b) :
        Matrix (Fin N) (Fin N) ℂ) i j *
        iteratedDeriv k (fun t : ℝ => jacobiState N a b t
          (fun l => if l = z then 1 else 0) j) 0 := by
  simp only [p85_1_component_initial_jet, Matrix.mulVec, dotProduct,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [pow_succ', Matrix.mul_apply]

theorem p86_3_local_recurrence (N : ℕ) (a b : Fin N → ℝ)
    (k : ℕ) (i z : Fin N) :
    (jacobiComplex N a b ^ (k+1)) i z =
      ∑ j : Fin N, (if i.val > j.val+1 ∨ j.val > i.val+1 then 0
        else jacobiComplex N a b i j * (jacobiComplex N a b ^ k) j z) := by
  rw [p86_3_power_recurrence]
  apply Finset.sum_congr rfl
  intro j hj
  split
  · rename_i h
    have hn : i ≠ j := by intro he; subst j; omega
    have h1 : i.val+1 ≠ j.val := by omega
    have h2 : j.val+1 ≠ i.val := by omega
    simp [jacobiComplex, jacobiReal, jacobiRealEntry, hn, h1, h2]
  · rfl

def p86_3_diff (c : ℕ → ℝ) (j : ℕ) : ℝ := c (j+1) - c j

theorem p86_3_third_difference (c : ℕ → ℝ) (j : ℕ) :
    p86_3_diff (p86_3_diff (p86_3_diff c)) j =
      c (j+3) - 3*c (j+2) + 3*c (j+1) - c j := by
  unfold p86_3_diff
  ring

theorem p86_3_second_difference_constant (c : ℕ → ℝ) (r : ℕ)
    (h : ∀ j < r, p86_3_diff (p86_3_diff (p86_3_diff c)) j = 0) :
    p86_3_diff (p86_3_diff c) r = p86_3_diff (p86_3_diff c) 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hr := h r (by omega)
    change p86_3_diff (p86_3_diff c) (r+1) -
      p86_3_diff (p86_3_diff c) r = 0 at hr
    rw [sub_eq_zero.mp hr]
    exact ih (fun j hj => h j (by omega))

theorem p86_3_first_defect (c : ℕ → ℝ) (r : ℕ)
    (h : ∀ j < r, p86_3_diff (p86_3_diff (p86_3_diff c)) j = 0) :
    p86_3_diff (p86_3_diff c) (r+1) =
      p86_3_diff (p86_3_diff c) 0 +
        p86_3_diff (p86_3_diff (p86_3_diff c)) r := by
  have he := p86_3_second_difference_constant c r h
  change _ = _ + (p86_3_diff (p86_3_diff c) (r+1) -
    p86_3_diff (p86_3_diff c) r)
  rw [he]
  ring

#print axioms p86_3_power_recurrence
#print axioms p86_3_physical_jet_recurrence
#print axioms p86_3_local_recurrence
#print axioms p86_3_third_difference
#print axioms p86_3_second_difference_constant
#print axioms p86_3_first_defect

end Lanzarini
