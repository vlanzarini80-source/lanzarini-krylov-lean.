import P87_8u_GroupSpatialDerivatives
open Filter
open scoped ENNReal BigOperators
namespace Lanzarini
noncomputable section

theorem p878v_power_leading (a b : ℕ → ℝ) (k : ℕ) :
    p871_power a b k k = ∏ j ∈ Finset.range k, (b (j+1) : ℂ) := by
  induction k with
  | zero => simp [p871_power]
  | succ k ih =>
    rw [Finset.prod_range_succ,← ih]
    change p871_step a b (p871_power a b k) (k+1) = _
    have h1 := p871_power_support a b k (k+1) (by omega)
    have h2 := p871_power_support a b k (k+1+1) (by omega)
    simp [p871_step,h1,h2, mul_comm]

theorem p878v_power_leading_ne_zero (a b : ℕ → ℝ)
    (hp : ∀ n, 0 < b (n+1)) (k : ℕ) :
    p871_power a b k k ≠ 0 := by
  rw [p878v_power_leading]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact_mod_cast (hp i).ne'

theorem p878v_single_in_cyclic_span (a b : ℕ → ℝ)
    (hp : ∀ n, 0 < b (n+1)) (k : ℕ) (c : ℂ) :
    (lp.single (2 : ℝ≥0∞) k c : p871_L2) ∈
      Submodule.span ℂ (Set.range (p871_powerL2 a b)) := by
  let S := Submodule.span ℂ (Set.range (p871_powerL2 a b))
  change (lp.single (2 : ℝ≥0∞) k c : p871_L2) ∈ S
  induction k using Nat.strong_induction_on generalizing c with
  | h k ih =>
    have hP : p871_powerL2 a b k ∈ S :=
      Submodule.subset_span ⟨k,rfl⟩
    have hsum : (∑ j ∈ Finset.range k,
        lp.single (2 : ℝ≥0∞) j (p871_power a b k j) : p871_L2) ∈ S :=
      S.sum_mem (fun j hj => ih j (Finset.mem_range.mp hj) _)
    have hsplit : p871_powerL2 a b k =
        (∑ j ∈ Finset.range k, lp.single (2 : ℝ≥0∞) j (p871_power a b k j)) +
        lp.single (2 : ℝ≥0∞) k (p871_power a b k k) := by
      rw [p871_powerL2_sum,Finset.sum_range_succ]
    have hlast : (lp.single (2 : ℝ≥0∞) k (p871_power a b k k) : p871_L2) ∈ S := by
      have h := S.sub_mem hP hsum
      rw [hsplit,add_sub_cancel_left] at h
      exact h
    have hsm := S.smul_mem (c / p871_power a b k k) hlast
    have he : (c / p871_power a b k k) •
        (lp.single (2 : ℝ≥0∞) k (p871_power a b k k) : p871_L2) =
        lp.single (2 : ℝ≥0∞) k c := by
      apply lp.ext
      funext n
      simp only [lp.coeFn_smul,lp.coeFn_single,Pi.smul_apply,smul_eq_mul]
      by_cases hn : n = k
      · subst n
        simp [div_mul_cancel₀ _ (p878v_power_leading_ne_zero a b hp k)]
      · simp [Pi.single_eq_of_ne hn]
    rw [he] at hsm
    exact hsm

theorem p878v_cyclic_span_eq_domain (a b : ℕ → ℝ)
    (hp : ∀ n, 0 < b (n+1)) :
    Submodule.span ℂ (Set.range (p871_powerL2 a b)) = p871_domain := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨k,rfl⟩
    exact p871_power_domain a b k
  · intro x hx
    obtain ⟨k,hk⟩ := hx
    have he : x = ∑ n ∈ Finset.range (k+1), lp.single (2 : ℝ≥0∞) n (x n) := by
      apply lp.ext
      funext n
      simp only [lp.coeFn_sum,lp.coeFn_single,Finset.sum_apply,Finset.sum_pi_single]
      split_ifs with hn
      · rfl
      · exact hk n (by simp only [Finset.mem_range] at hn; omega)
    rw [he]
    exact Submodule.sum_mem _ (fun n hn => p878v_single_in_cyclic_span a b hp n (x n))

theorem p878v_cyclic_span_dense (a b : ℕ → ℝ) (hp : ∀ n, 0 < b (n+1)) :
    Dense (↑(Submodule.span ℂ (Set.range (p871_powerL2 a b))) : Set p871_L2) := by
  rw [p878v_cyclic_span_eq_domain a b hp]
  exact p872_dense_domain

#print axioms p878v_power_leading
#print axioms p878v_power_leading_ne_zero
#print axioms p878v_single_in_cyclic_span
#print axioms p878v_cyclic_span_eq_domain
#print axioms p878v_cyclic_span_dense
end
end Lanzarini
