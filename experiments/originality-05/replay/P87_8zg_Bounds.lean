import P87_8zf_PhysicalEquivalence
open scoped BigOperators
namespace Lanzarini
noncomputable section

-- A product estimate in absolute error, with separately tracked sizes.
theorem p878zg_mul_sub_bound (x y u v : ℂ) (X Y ex ey : ℝ)
    (hx : ‖x‖ ≤ X) (hv : ‖v‖ ≤ Y)
    (he : ‖x-u‖ ≤ ex) (hf : ‖y-v‖ ≤ ey) :
    ‖x*y-u*v‖ ≤ X*ey+ex*Y := by
  rw [show x*y-u*v=x*(y-v)+(x-u)*v by ring]
  calc
    _ ≤ ‖x*(y-v)‖+‖(x-u)*v‖ := norm_add_le _ _
    _ = ‖x‖*‖y-v‖+‖x-u‖*‖v‖ := by rw [norm_mul,norm_mul]
    _ ≤ _ := by
      have hnX := (norm_nonneg x).trans hx
      have hnex := (norm_nonneg (x-u)).trans he
      gcongr

-- Entrywise power bounds.  The estimates deliberately allow a factor N
-- per multiplication rather than presupposing an optimal sparse bound.
theorem p878zg_matrix_power_bound {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (A : ℝ) (hA : 1 ≤ A) (hH : ∀ i j, ‖H i j‖ ≤ A)
    (k : ℕ) (i j : Fin N) :
    ‖(H^k) i j‖ ≤ ((N:ℝ)*A)^k := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply,pow_succ]
    calc
      _ ≤ ∑ l : Fin N, ‖(H^k) i l*H l j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin N, ((N:ℝ)*A)^k*A := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul]
        exact mul_le_mul (ih i l) (hH l j) (norm_nonneg _) (by positivity)
      _ = _ := by simp; ring

theorem p878zg_matrix_power_error {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℂ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hH : ∀ i j, ‖H i j‖ ≤ A) (hG : ∀ i j, ‖G i j‖ ≤ A)
    (hHG : ∀ i j, ‖H i j-G i j‖ ≤ δ)
    (k : ℕ) (i j : Fin N) :
    ‖(H^k) i j-(G^k) i j‖ ≤ (k:ℝ)*δ*((N:ℝ)*A)^k := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ H,pow_succ G,Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ l : Fin N, ‖(H^k) i l*H l j-(G^k) i l*G l j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin N, (((N:ℝ)*A)^k*(δ*A)+((k:ℝ)*δ*((N:ℝ)*A)^k)*A) := by
        apply Finset.sum_le_sum
        intro l _
        exact p878zg_mul_sub_bound _ _ _ _ _ _ _ _
          (p878zg_matrix_power_bound H A hA hH k i l) (hG l j)
          (ih i l) ((hHG l j).trans (by nlinarith))
      _ = _ := by simp [Nat.cast_add,pow_succ]; ring

theorem p878zg_jacobi_bound {N : ℕ} (a b : Fin N → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ A) (i j : Fin N) :
    ‖jacobiComplex N a b i j‖ ≤ A := by
  change ‖((jacobiRealEntry a b i j : ℝ):ℂ)‖ ≤ A
  rw [Complex.norm_real,Real.norm_eq_abs]
  unfold jacobiRealEntry
  split
  · exact ha i
  · split
    · exact hb i
    · split
      · exact hb j
      · simpa

theorem p878zg_jacobi_error {N : ℕ} (a c b d : Fin N → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i-c i| ≤ δ) (hb : ∀ i, |b i-d i| ≤ δ) (i j : Fin N) :
    ‖jacobiComplex N a b i j-jacobiComplex N c d i j‖ ≤ δ := by
  change ‖((jacobiRealEntry a b i j : ℝ):ℂ)-((jacobiRealEntry c d i j : ℝ):ℂ)‖ ≤ δ
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  unfold jacobiRealEntry
  by_cases h : i=j
  · simp [h,ha]
  · by_cases h₁ : i.val+1=j.val
    · simp [h,h₁,hb]
    · by_cases h₂ : j.val+1=i.val
      · simp [h,h₁,h₂,hb]
      · simp [h,h₁,h₂,hδ]

theorem p878zg_phase_bound (k l : ℕ) : ‖p878zb_phase k l‖ ≤ 1 := by
  have hf (n : ℕ) : ‖(-Complex.I)^n/(n.factorial:ℂ)‖ ≤ 1 := by
    rw [norm_div,norm_pow,norm_neg,Complex.norm_I,one_pow]
    have hn : ‖(n.factorial:ℂ)‖ = (n.factorial:ℝ) := by simp
    rw [hn]
    have hp : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    exact (div_le_one (by positivity)).mpr hp
  unfold p878zb_phase
  rw [norm_mul,norm_star]
  exact mul_le_one₀ (hf k) (norm_nonneg _) (hf l)

#print axioms p878zg_mul_sub_bound
#print axioms p878zg_matrix_power_bound
#print axioms p878zg_matrix_power_error
#print axioms p878zg_jacobi_bound
#print axioms p878zg_jacobi_error
#print axioms p878zg_phase_bound
end
end Lanzarini
