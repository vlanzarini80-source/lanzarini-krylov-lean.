import P87_8zs_WordPath
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem p878zs_word_norm {N : ℕ} (a : Fin N → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (w : List (Fin 3)) (i j : Fin N) : ‖p878zs_wordProd a w i j‖ ≤ 1 := by
  induction w generalizing i j with
  | nil => simp [p878zs_wordProd,Matrix.one_apply]; split <;> simp
  | cons s w ih =>
    rw [p878zs_wordProd,Matrix.mul_apply]
    let S : Finset (Fin N) := Finset.univ.filter fun k => p878zs_step a s k j ≠ 0
    have hc : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have h1 := p878zs_step_support a s x j (Finset.mem_filter.mp hx).2
      have h2 := p878zs_step_support a s y j (Finset.mem_filter.mp hy).2
      exact Fin.ext (by omega)
    have hsum : ∑ k : Fin N, p878zs_wordProd a w i k * p878zs_step a s k j =
        ∑ k ∈ S, p878zs_wordProd a w i k * p878zs_step a s k j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro k _ hk
      have h : p878zs_step a s k j=0 := by
        by_contra hn
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      simp [h]
    rw [hsum]
    calc
      _ ≤ ∑ k ∈ S, ‖p878zs_wordProd a w i k * p878zs_step a s k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ S, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul]
        exact mul_le_one₀ (ih i k) (norm_nonneg _) (p878zs_step_norm a ha s k j)
      _ ≤ 1 := by simpa using (show (S.card:ℝ) ≤ 1 by exact_mod_cast hc)

-- Under the single-bump diagonal, a nonzero stationary step must occur at m.
theorem p878zs_mark_step {N : ℕ} (t : ℝ) (m : ℕ) (i j : Fin N)
    (h : p878zs_step (fun l : Fin N => if l.val=m then t else 0) 2 i j ≠ 0) :
    i=j ∧ j.val=m := by
  by_cases hij : i=j
  · subst i
    by_cases hj : j.val=m
    · exact ⟨rfl,hj⟩
    · simp [p878zs_step,hj] at h
  · simp [p878zs_step,hij] at h

-- A stationary letter in a nonzero bump word occurs at an actually
-- visited site. The prefix/suffix displacements are derived, not assumed.
theorem p878zs_mark_split {N : ℕ} (t : ℝ) (m : ℕ) (u v : List (Fin 3)) (i j : Fin N)
    (h : p878zs_wordProd (fun l : Fin N => if l.val=m then t else 0) (u++2::v) i j ≠ 0) :
    p878zr_displacement u=(m:ℤ)-(j.val:ℤ) ∧
      p878zr_displacement v=(i.val:ℤ)-(m:ℤ) := by
  induction u generalizing j with
  | nil =>
    simp only [List.nil_append,p878zs_wordProd,Matrix.mul_apply] at h
    have hex : ∃ k : Fin N, p878zs_wordProd (fun l : Fin N => if l.val=m then t else 0) v i k *
        p878zs_step (fun l : Fin N => if l.val=m then t else 0) 2 k j ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact h (Finset.sum_eq_zero fun k _ => hn k)
    obtain ⟨k,hk⟩ := hex
    obtain ⟨hkj,hjm⟩ := p878zs_mark_step t m k j (right_ne_zero_of_mul hk)
    have hv := p878zs_word_support _ v i k (left_ne_zero_of_mul hk)
    subst k
    simp [p878zr_displacement,hjm] at hv ⊢
    exact hv.symm
  | cons s u ih =>
    simp only [List.cons_append,p878zs_wordProd,Matrix.mul_apply] at h
    have hex : ∃ k : Fin N, p878zs_wordProd (fun l : Fin N => if l.val=m then t else 0) (u++2::v) i k *
        p878zs_step (fun l : Fin N => if l.val=m then t else 0) s k j ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact h (Finset.sum_eq_zero fun k _ => hn k)
    obtain ⟨k,hk⟩ := hex
    obtain ⟨hu,hv⟩ := ih k (left_ne_zero_of_mul hk)
    have hs := p878zs_step_support _ s k j (right_ne_zero_of_mul hk)
    rw [p878zs_displacement_cons]
    exact ⟨by omega,hv⟩

end
end Lanzarini
