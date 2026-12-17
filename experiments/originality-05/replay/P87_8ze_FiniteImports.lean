import P87_7_Transfer
import P87_8zd_Statements
open Filter Asymptotics
open scoped Topology BigOperators Matrix.Norms.Operator
namespace Lanzarini
noncomputable section

-- The finite API uses outgoing edges, the infinite API incoming edges.
def p878_finA (M : ℕ) (a : ℕ → ℝ) : Fin M → ℝ := fun i => a i.val
def p878_finB (M : ℕ) (b : ℕ → ℝ) : Fin M → ℝ := fun i => b (i.val+1)

theorem p878_cut_matrix_step (M : ℕ) (a b : ℕ → ℝ) (x : ℕ → ℂ)
    (i : Fin M) :
    p871_step a (p877_cut_b M b) x i.val =
      (jacobiComplex M (p878_finA M a) (p878_finB M b)).mulVec
        (fun j => x j.val) i := by
  classical
  let A := jacobiComplex M (p878_finA M a) (p878_finB M b)
  have he (j : Fin M) : A i j * x j.val =
      (if j = i then (a i.val : ℂ)*x i.val else 0) +
      (if j.val = i.val+1 then (b (i.val+1) : ℂ)*x (i.val+1) else 0) +
      (if j.val+1 = i.val then (b i.val : ℂ)*x (i.val-1) else 0) := by
    by_cases h : j = i
    · subst j; simp [A,jacobiComplex,jacobiReal,jacobiRealEntry,p878_finA,p878_finB]
    · have h' : i ≠ j := Ne.symm h
      by_cases h1 : j.val = i.val+1
      · have h2 : j.val+1 ≠ i.val := by omega
        have h3 : i.val+1+1 ≠ i.val := by omega
        simp [A,jacobiComplex,jacobiReal,jacobiRealEntry,p878_finA,p878_finB,h,h',h1,h2,h3,show i.val+1 ≠ i.val by omega]
      · by_cases h2 : j.val+1 = i.val
        · have hv : j.val = i.val-1 := by omega
          have h1' : i.val+1 ≠ j.val := Ne.symm h1
          have hv1 : i.val-1+1 = i.val := by omega
          have hv2 : i.val+1 ≠ i.val-1 := by omega
          simp [A,jacobiComplex,jacobiReal,jacobiRealEntry,p878_finA,p878_finB,h,h',h1,h1',h2,hv,hv1,hv2]
        · have h1' : i.val+1 ≠ j.val := Ne.symm h1
          simp [A,jacobiComplex,jacobiReal,jacobiRealEntry,p878_finA,p878_finB,h,h',h1,h1',h2]
  change _ = ∑ j : Fin M, A i j * x j.val
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have hdiag : (∑ j : Fin M, if j = i then (a i.val : ℂ)*x i.val else 0) = (a i.val : ℂ)*x i.val := by simp
  rw [hdiag]
  have hup : (∑ j : Fin M, if j.val = i.val+1 then (b (i.val+1) : ℂ)*x (i.val+1) else 0) =
      (p877_cut_b M b (i.val+1) : ℂ)*x (i.val+1) := by
    by_cases hi : i.val+1 < M
    · let j : Fin M := ⟨i.val+1,hi⟩
      rw [Finset.sum_eq_single j]
      · simp [j,p877_cut_b,hi]
      · intro l hl hne
        have hh : l.val ≠ i.val+1 := fun h => hne (Fin.ext h)
        simp [hh]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [p877_cut_b,hi]
      · intro j hj
        have hh : j.val ≠ i.val+1 := by omega
        simp [hh]
  have hdown : (∑ j : Fin M, if j.val+1 = i.val then (b i.val : ℂ)*x (i.val-1) else 0) =
      (if i.val = 0 then 0 else (p877_cut_b M b i.val : ℂ)*x (i.val-1)) := by
    by_cases hi : i.val = 0
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro j hj; simp [hi]
    · let j : Fin M := ⟨i.val-1,by omega⟩
      rw [Finset.sum_eq_single j]
      · have hj : j.val+1 = i.val := by dsimp [j]; omega
        simp [hj,hi,p877_cut_b,i.isLt]
      · intro l hl hne
        have hh : l.val+1 ≠ i.val := by
          intro h; apply hne; apply Fin.ext; dsimp [j]; omega
        simp [hh]
      · simp
  rw [hup,hdown]
  rfl

theorem p878_cut_matrix_power (M : ℕ) (a b : ℕ → ℝ) (z : Fin M)
    (hz : z.val = 0) (k : ℕ) (i : Fin M) :
    p871_power a (p877_cut_b M b) k i.val =
      (jacobiComplex M (p878_finA M a) (p878_finB M b)^k) i z := by
  induction k generalizing i with
  | zero =>
    have he : i.val = 0 ↔ i = z := ⟨fun h => Fin.ext (h.trans hz.symm),fun h => h ▸ hz⟩
    simp [p871_power,Matrix.one_apply,he]
  | succ k ih =>
    rw [p871_power,p878_cut_matrix_step,pow_succ',Matrix.mul_apply,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih j]
end
end Lanzarini
