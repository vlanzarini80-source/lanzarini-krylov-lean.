import P87_8zs_WordClosed
namespace Lanzarini
noncomputable section
open scoped BigOperators

-- A cut inserts a diagonal weight at the intervening vertex.
def p878zs_weightedWord {N : ℕ} (a : Fin N → ℝ) (u v : List (Fin 3))
    (W : Fin N → ℂ) (z : Fin N) : ℂ :=
  ∑ i : Fin N, W i * (p878zs_wordProd a v z i * p878zs_wordProd a u i z)

-- Nonzero terms have the same intermediate coordinate, determined by u.
theorem p878zs_weighted_single {N : ℕ} (a : Fin N → ℝ) (u v : List (Fin 3))
    (W : Fin N → ℂ) (z i : Fin N) (hi : p878zs_wordProd a u i z ≠ 0) :
    p878zs_weightedWord a u v W z = W i * p878zs_wordProd a (u++v) z z := by
  have he (j : Fin N) (hj : j≠i) : p878zs_wordProd a u j z = 0 := by
    by_contra hn
    have h1 := p878zs_word_support a u i z hi
    have h2 := p878zs_word_support a u j z hn
    exact hj (Fin.ext (by omega))
  unfold p878zs_weightedWord
  rw [Finset.sum_eq_single i]
  · rw [p878zs_word_append,Matrix.mul_apply,Finset.sum_eq_single i]
    · intro j _ hj
      simp [he j hj]
    · simp
  · intro j _ hj
    simp [he j hj]
  · simp

theorem p878zs_weighted_norm {N : ℕ} (a : Fin N → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (u v : List (Fin 3)) (W : Fin N → ℂ) (z : Fin N) (B : ℝ)
    (hB : 0 ≤ B) (hW : ∀ i, ‖W i‖ ≤ B) :
    ‖p878zs_weightedWord a u v W z‖ ≤ B := by
  by_cases h : ∃ i, p878zs_wordProd a u i z ≠ 0
  · obtain ⟨i,hi⟩ := h
    rw [p878zs_weighted_single a u v W z i hi,norm_mul]
    exact (mul_le_mul_of_nonneg_left (p878zs_word_norm a ha (u++v) z z) (norm_nonneg _)).trans (by simpa using hW i)
  · push_neg at h
    simp [p878zs_weightedWord,h,hB]

-- Equality of products with weight if no changed diagonal is ever traversed.
theorem p878zs_weighted_marked {N : ℕ} (t : ℝ) (m : ℕ) (u v : List (Fin 3))
    (W : Fin N → ℂ) (z : Fin N) (hz : z.val=0)
    (h : p878zs_weightedWord (fun i : Fin N => if i.val=m then t else 0) u v W z ≠
       p878zs_weightedWord (fun _ : Fin N => 0) u v W z) :
    ∃ x y, u++v=x++2::y ∧ p878zr_displacement x=(m:ℤ) ∧ p878zr_displacement y=-(m:ℤ) := by
  let a : Fin N → ℝ := fun i => if i.val=m then t else 0
  let c : Fin N → ℝ := fun _ => 0
  have hstat : (2:Fin 3) ∈ u++v := by
    by_contra hn
    have hu : (2:Fin 3) ∉ u := fun h => hn (List.mem_append_left _ h)
    have hv : (2:Fin 3) ∉ v := fun h => hn (List.mem_append_right _ h)
    apply h
    simp only [p878zs_weightedWord]
    rw [p878zs_no_stationary_eq a c u hu,p878zs_no_stationary_eq a c v hv]
  have hc : p878zs_weightedWord c u v W z=0 := by
    rcases List.mem_append.mp hstat with hu|hv
    · simp [p878zs_weightedWord,c,p878zs_flat_stationary_zero u hu]
    · simp [p878zs_weightedWord,c,p878zs_flat_stationary_zero v hv]
  have hb : p878zs_weightedWord a u v W z ≠ 0 := by
    change p878zs_weightedWord a u v W z ≠ p878zs_weightedWord c u v W z at h
    rwa [hc] at h
  have he : ∃ i, p878zs_wordProd a u i z ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hb (by simp [p878zs_weightedWord,hn])
  obtain ⟨i,hi⟩ := he
  rw [p878zs_weighted_single a u v W z i hi] at hb
  apply p878zs_closed_marked t m (u++v) z hz
  change p878zs_wordProd a (u++v) z z ≠ p878zs_wordProd c (u++v) z z
  rw [show p878zs_wordProd c (u++v)=0 from p878zs_flat_stationary_zero _ hstat]
  exact right_ne_zero_of_mul hb

end
end Lanzarini
