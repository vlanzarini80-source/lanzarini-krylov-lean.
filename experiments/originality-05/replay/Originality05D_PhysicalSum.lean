import Originality05D_Reindex
namespace Lanzarini.Originality05D
open Finset
noncomputable section

def splitWeight (p k : ℕ) : ℂ := (-1:ℂ)^(p+k) * ((2*p).choose k:ℂ)

def closedGuard {M n : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (z : Fin M)
    (w : Fin (n+1) → Fin M) : ℂ :=
  if wordAt w 0=z ∧ wordAt w n=z then p878y_walkMonomial A (wordAt w) n else 0

def closedCoeff {M : ℕ} (p : ℕ) (w : Fin (2*p+1) → Fin M) : ℂ :=
  ∑ r ∈ range (2*p+1), (wordAt w r).val * splitWeight p r

theorem splitWeight_reflect (p k : ℕ) (hk : k≤2*p) :
    splitWeight p (2*p-k) = splitWeight p k := by
  unfold splitWeight
  rw [Nat.choose_symm hk]
  have h : (-1:ℂ)^(2*p-k) = (-1:ℂ)^k := by
    have hh : (-1:ℂ)^(2*p-k)*(-1:ℂ)^k=1 := by
      rw [←pow_add,show 2*p-k+k=2*p by omega,pow_mul]
      norm_num
    have h2 : (-1:ℂ)^k*(-1:ℂ)^k=1 := by rw [←mul_pow];norm_num
    calc
      _ = (-1:ℂ)^(2*p-k)*((-1:ℂ)^k*(-1:ℂ)^k) := by rw [h2,mul_one]
      _ = _ := by rw [←mul_assoc,hh,one_mul]
  rw [pow_add,pow_add,h]

theorem closedCoeff_reflect {M : ℕ} (p : ℕ) (w : Fin (2*p+1) → Fin M) :
    (∑ k ∈ range (2*p+1), (wordAt w (2*p-k)).val * splitWeight p k) = closedCoeff p w := by
  unfold closedCoeff
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have hh : k≤2*p := by have := mem_range.mp hk; omega
  rw [show 2*p+1-1-k=2*p-k by omega,show 2*p-(2*p-k)=k by omega,splitWeight_reflect p k hh]

theorem physical_closed_sum (A β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : p878zl_admissible A β p878zk_flat b)
    (p M : ℕ) (z : Fin M) (hz : z.val=0) (hM : 2*p+1<M) :
    iteratedDeriv (2*p) (p878ze_K p878zk_flat b) 0 =
      (∑ w : Fin (2*p+1) → Fin M, closedCoeff p w *
        closedGuard (jacobiComplex M (fun _ => 0) (p878_finB M b)) z w).re := by
  rw [originality05C_semi_closed_leibniz A β hβ b hb p M z hz hM]
  let J := jacobiComplex M (fun _ => 0) (p878_finB M b)
  congr 1
  calc
    _ = ∑ k ∈ range (2*p+1), splitWeight p k *
        ∑ w : Fin (2*p+1) → Fin M, (wordAt w (2*p-k)).val * closedGuard J z w := by
      apply sum_congr rfl
      intro k hk
      have hh : 2*p-k+k=2*p := by have := mem_range.mp hk; omega
      simp only [closedGuard]
      rw [← split_sum_fixed hh J z, mul_sum]
      apply sum_congr rfl
      intro i hi
      unfold splitWeight
      dsimp [J]
      ring
    _ = ∑ w : Fin (2*p+1) → Fin M, closedCoeff p w * closedGuard J z w := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro w hw
      rw [← closedCoeff_reflect p w, sum_mul]
      apply sum_congr rfl
      intro k hk
      ring

#print axioms splitWeight_reflect
#print axioms closedCoeff_reflect
#print axioms physical_closed_sum
end
end Lanzarini.Originality05D
