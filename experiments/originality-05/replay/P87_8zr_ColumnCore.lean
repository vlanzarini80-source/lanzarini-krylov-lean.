import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace Lanzarini
noncomputable section
open scoped BigOperators

-- No dependency on the old large physical module import.
theorem p878zr_column_erased {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (j : Fin N) (S : Finset (Fin N)) (t : ℝ)
    (hj : j ∈ S) (hcard : S.card ≤ 3) (hd : ‖H j j‖ ≤ t)
    (hoff : ∀ i ∈ S.erase j, ‖H i j‖ ≤ 1)
    (hz : ∀ i, i ∉ S → H i j = 0) :
    ∑ i, ‖H i j‖ ≤ 2+t := by
  have hc : (S.erase j).card ≤ 2 := by
    have hh := Finset.card_erase_add_one hj
    omega
  have he : ∑ i ∈ S.erase j, ‖H i j‖ ≤ 2 := by
    calc
      _ ≤ ∑ _ ∈ S.erase j, (1:ℝ) := Finset.sum_le_sum hoff
      _ = (S.erase j).card := by simp
      _ ≤ _ := by exact_mod_cast hc
  rw [←Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [hz i hi,norm_zero])]
  rw [←Finset.add_sum_erase _ _ hj]
  linarith

theorem p878zr_column_power_core {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (L : ℝ) (hL : 0 ≤ L) (hc : ∀ j, ∑ i, ‖H i j‖ ≤ L)
    (k : ℕ) (z : Fin N) : ∑ i, ‖(H^k) i z‖ ≤ L^k := by
  induction k with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    rw [Finset.sum_eq_single z]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  | succ k ih =>
    rw [pow_succ',pow_succ]
    calc
      _ ≤ ∑ i, ∑ j, ‖H i j‖*‖(H^k) j z‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [Matrix.mul_apply]
        simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => H i j*(H^k) j z)
      _ = ∑ j, (∑ i, ‖H i j‖)*‖(H^k) j z‖ := by rw [Finset.sum_comm]; simp [Finset.sum_mul]
      _ ≤ ∑ j, L*‖(H^k) j z‖ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)
      _ = L*(∑ j, ‖(H^k) j z‖) := by rw [Finset.mul_sum]
      _ ≤ _ := by rw [mul_comm (L^k)]; exact mul_le_mul_of_nonneg_left ih hL

theorem p878zr_number_core {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (L : ℝ) (hL : 0 ≤ L) (hc : ∀ j, ∑ i, ‖H i j‖ ≤ L) (k : ℕ)
    (z : Fin N) (hs : ∀ i : Fin N, k < i.val → (H^k) i z = 0) :
    ∑ i, (i.val:ℝ)*‖(H^k) i z‖ ≤ (k:ℝ)*L^k := by
  calc
    _ ≤ ∑ i, (k:ℝ)*‖(H^k) i z‖ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val ≤ k
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (norm_nonneg _)
      · rw [hs i (by omega),norm_zero,mul_zero,mul_zero]
    _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (p878zr_column_power_core H L hL hc k z) (by positivity)
#print axioms p878zr_column_erased
#print axioms p878zr_column_power_core
#print axioms p878zr_number_core
end
end Lanzarini
