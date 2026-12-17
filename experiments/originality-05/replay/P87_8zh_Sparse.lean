import P87_8zg_Bounds
open scoped BigOperators
namespace Lanzarini
noncomputable section

-- An explicit finite cover of the band in a column; at most three indices.
def p878zh_neighbors {N : ℕ} (j : Fin N) : Finset (Fin N) :=
  {j} ∪ ((Finset.univ.filter fun i : Fin N => i.val+1=j.val) ∪
    (Finset.univ.filter fun i : Fin N => j.val+1=i.val))

theorem p878zh_neighbors_card {N : ℕ} (j : Fin N) :
    (p878zh_neighbors j).card ≤ 3 := by
  have h₁ : (Finset.univ.filter fun i : Fin N => i.val+1=j.val).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp at hx hy
    exact Fin.ext (by omega)
  have h₂ : (Finset.univ.filter fun i : Fin N => j.val+1=i.val).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp at hx hy
    exact Fin.ext (by omega)
  unfold p878zh_neighbors
  have h := Finset.card_union_le ({j} : Finset (Fin N)) ((Finset.univ.filter fun i : Fin N => i.val+1=j.val) ∪ (Finset.univ.filter fun i : Fin N => j.val+1=i.val))
  have h' := Finset.card_union_le (Finset.univ.filter fun i : Fin N => i.val+1=j.val) (Finset.univ.filter fun i : Fin N => j.val+1=i.val)
  simp only [Finset.card_singleton] at h
  omega

theorem p878zh_outside_band {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : p878zd_Banded H) (i j : Fin N) (hi : i ∉ p878zh_neighbors j) : H i j=0 := by
  apply hH
  simp [p878zh_neighbors] at hi
  have hne : i.val ≠ j.val := fun h => hi.1 (Fin.ext h)
  omega

theorem p878zh_sum_band_bound {N : ℕ} (j : Fin N) (f : Fin N → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ i, f i ≤ B)
    (hz : ∀ i, i ∉ p878zh_neighbors j → f i=0) :
    ∑ i, f i ≤ 3*B := by
  rw [←Finset.sum_subset (Finset.subset_univ (p878zh_neighbors j)) (fun i _ hi => hz i hi)]
  calc
    _ ≤ ∑ _ ∈ p878zh_neighbors j, B := Finset.sum_le_sum (fun i _ => hf i)
    _ = ((p878zh_neighbors j).card:ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast p878zh_neighbors_card j) hB

-- Column-summed absolute mass, not dimension times a maximum entry.
theorem p878zh_column_power {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hband : p878zd_Banded H) (A : ℝ) (hA : 1 ≤ A)
    (hH : ∀ i j, ‖H i j‖ ≤ A) (k : ℕ) (z : Fin N) :
    ∑ i, ‖(H^k) i z‖ ≤ (3*A)^k := by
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
      _ ≤ ∑ j, (3*A)*‖(H^k) j z‖ := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact p878zh_sum_band_bound j _ A (by linarith) (fun i => hH i j)
          (fun i hi => by rw [p878zh_outside_band H hband i j hi,norm_zero])
      _ = (3*A)*(∑ j, ‖(H^k) j z‖) := by rw [Finset.mul_sum]
      _ ≤ _ := by rw [mul_comm ((3*A)^k)]; exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem p878zh_column_error {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℂ)
    (hHband : p878zd_Banded H) (hGband : p878zd_Banded G)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hH : ∀ i j, ‖H i j‖ ≤ A) (hG : ∀ i j, ‖G i j‖ ≤ A)
    (hHG : ∀ i j, ‖H i j-G i j‖ ≤ δ) (k : ℕ) (z : Fin N) :
    ∑ i, ‖(H^k) i z-(G^k) i z‖ ≤ (k:ℝ)*δ*(3*A)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' H,pow_succ' G]
    have hcol (j : Fin N) : ∑ i, ‖G i j‖ ≤ 3*A :=
      p878zh_sum_band_bound j _ A (by linarith) (fun i => hG i j)
        (fun i hi => by rw [p878zh_outside_band G hGband i j hi,norm_zero])
    have hcd (j : Fin N) : ∑ i, ‖H i j-G i j‖ ≤ 3*δ :=
      p878zh_sum_band_bound j _ δ hδ (fun i => hHG i j)
        (fun i hi => by rw [p878zh_outside_band H hHband i j hi,p878zh_outside_band G hGband i j hi,sub_self,norm_zero])
    calc
      _ ≤ ∑ i, ∑ j, (‖H i j-G i j‖*‖(H^k) j z‖+
           ‖G i j‖*‖(H^k) j z-(G^k) j z‖) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [show H i j*(H^k) j z-G i j*(G^k) j z =
           (H i j-G i j)*(H^k) j z+G i j*((H^k) j z-(G^k) j z) by ring]
        simpa only [norm_mul] using norm_add_le ((H i j-G i j)*(H^k) j z) (G i j*((H^k) j z-(G^k) j z))
      _ = ∑ j, ((∑ i, ‖H i j-G i j‖)*‖(H^k) j z‖+
           (∑ i, ‖G i j‖)*‖(H^k) j z-(G^k) j z‖) := by
        rw [Finset.sum_comm]; simp [Finset.sum_add_distrib,Finset.sum_mul]
      _ ≤ ∑ j, (3*δ*‖(H^k) j z‖+3*A*‖(H^k) j z-(G^k) j z‖) := by
        apply Finset.sum_le_sum
        intro j _
        exact add_le_add (mul_le_mul_of_nonneg_right (hcd j) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hcol j) (norm_nonneg _))
      _ = 3*δ*(∑ j, ‖(H^k) j z‖)+3*A*(∑ j, ‖(H^k) j z-(G^k) j z‖) := by
        simp [Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ 3*δ*(3*A)^k+3*A*((k:ℝ)*δ*(3*A)^k) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (p878zh_column_power H hHband A hA hH k z) (by positivity))
          (mul_le_mul_of_nonneg_left ih (by positivity))
      _ ≤ _ := by
        rw [Nat.cast_succ,pow_succ]
        have h : 0 ≤ δ*(3*A)^k*(A-1) := mul_nonneg (by positivity) (sub_nonneg.mpr hA)
        nlinarith [h]

#print axioms p878zh_neighbors_card
#print axioms p878zh_outside_band
#print axioms p878zh_sum_band_bound
#print axioms p878zh_column_power
#print axioms p878zh_column_error
end
end Lanzarini
