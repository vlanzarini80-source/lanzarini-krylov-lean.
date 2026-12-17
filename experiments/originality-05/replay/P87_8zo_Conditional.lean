import P87_8zo_Secant
import P87_8zn_LocalFactorial
namespace Lanzarini
noncomputable section
open scoped BigOperators

-- A polynomial/exponential norm growth of the signed normalized inverse
-- would imply factorial Hölder stability. The growth assumption is a
-- separate, explicit gate, not certified for all Jacobi chains.
theorem p878zo_norm_data_cell (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (j m : ℕ) (hjm : j ≤ m) :
    |p878zo_normFactor j*p878zl_dataK a b c d (2*j)| ≤
      p878zl_dataDist R a b c d * (max 1 ((R⁻¹)^2))^m * p878zo_normFactor m ∧
    |p878zo_normFactor j*p878zl_dataQ a b c d (2*j)| ≤
      p878zl_dataDist R a b c d * (max 1 ((R⁻¹)^2))^m * p878zo_normFactor m := by
  let D := p878zl_dataDist R a b c d
  let B := max 1 ((R⁻¹)^2)
  have hD : 0 ≤ D := p878zl_data_nonneg R hR.le a b c d
  have hB : 1 ≤ B := le_max_left _ _
  have hF : p878zo_normFactor j ≤ p878zo_normFactor m := by
    unfold p878zo_normFactor
    gcongr
  have hF0 : 0 ≤ p878zo_normFactor j := by unfold p878zo_normFactor; positivity
  have hp : (R^(2*j))⁻¹ ≤ B^m := by
    calc
      _ = ((R⁻¹)^2)^j := by rw [←inv_pow,pow_mul]
      _ ≤ B^j := pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
      _ ≤ B^m := pow_le_pow_right₀ hB hjm
  have h (u : ℝ) (hu : |u| *R^(2*j) ≤ D) :
      |p878zo_normFactor j*u| ≤ D*B^m*p878zo_normFactor m := by
    have hu' : |u| ≤ D*(R^(2*j))⁻¹ := by
      rw [←div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).mpr hu
    rw [abs_mul,abs_of_nonneg hF0]
    calc
      _ ≤ p878zo_normFactor j*(D*(R^(2*j))⁻¹) := mul_le_mul_of_nonneg_left hu' hF0
      _ ≤ p878zo_normFactor m*(D*B^m) := mul_le_mul hF (mul_le_mul_of_nonneg_left hp hD) (by positivity) (by unfold p878zo_normFactor; positivity)
      _ = _ := by ring
  obtain ⟨hk,hq⟩ := p878zl_data_cell A β R hA hβ hR.le a b c d ha hc (2*j)
  exact ⟨h _ hk,h _ hq⟩

-- Conditional row certificate for an explicit signed inverse of normalized
-- coefficients. The row can depend on the pair of chains.
theorem p878zo_inverse_row_bound (A β R L : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (hL : 0 ≤ L) (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (u v : ℕ → ℝ) (e : ℝ)
    (he : e=∑ j ∈ Finset.range (m+1),
      (u j*(p878zo_normFactor j*p878zl_dataK a b c d (2*j))+
       v j*(p878zo_normFactor j*p878zl_dataQ a b c d (2*j))))
    (hn : ∑ j ∈ Finset.range (m+1), (|u j|+|v j|) ≤ L) :
    |e| ≤ L*(p878zl_dataDist R a b c d * (max 1 ((R⁻¹)^2))^m*p878zo_normFactor m) := by
  let C := p878zl_dataDist R a b c d * (max 1 ((R⁻¹)^2))^m*p878zo_normFactor m
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (p878zl_data_nonneg R hR.le a b c d) (by positivity)) (by unfold p878zo_normFactor; positivity)
  rw [he]
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), |u j*(p878zo_normFactor j*p878zl_dataK a b c d (2*j))+
       v j*(p878zo_normFactor j*p878zl_dataQ a b c d (2*j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (m+1), (|u j|+|v j|)*C := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hk,hq⟩ := p878zo_norm_data_cell A β R hA hβ hR a b c d ha hc j m (by have := Finset.mem_range.mp hj; omega)
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul] at hk hq ⊢
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hn hC

-- Factorial absorption for a proposed exponentially bounded signed row
-- after normalizing data by (m!)². Includes the shifted edge index.
theorem p878zo_weight_absorb (B α p : ℝ) (hB : 0 ≤ B) (hα : 0 < α) (hp : 2*α < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      p878zm_fact p n*(B^n*p878zo_normFactor n)^α ≤ C := by
  obtain ⟨C,hC,h⟩ := p878zn_factorial_absorption (B^α) (p-2*α) (by positivity) (by linarith)
  refine ⟨C,hC,?_⟩
  intro n
  have hf : 0 < (n.factorial:ℝ) := by positivity
  unfold p878zm_fact p878zo_normFactor
  rw [Real.mul_rpow (by positivity) (by positivity),p878zm_pow_rpow B hB n α,p878zm_pow_rpow _ hf.le 2 α]
  have he : (((n.factorial:ℝ)^α)^2)=(n.factorial:ℝ)^(2*α) := by rw [pow_two,←Real.rpow_add hf]; congr 1; ring
  rw [he]
  have hh := h n
  rw [Real.rpow_sub hf] at hh
  refine (le_of_eq ?_).trans hh
  field_simp
  <;> ring

end
end Lanzarini
