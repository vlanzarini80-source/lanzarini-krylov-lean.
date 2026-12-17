import Mathlib
namespace Lanzarini.Originality05C
open Finset
noncomputable section

theorem finite_jacobian_majorant {ι : Type*} (s : Finset ι) (term : ι → ℝ)
    (P T : ℝ) (n : ℕ) (hP : 0 < P) (hT : 0 ≤ T)
    (hc : s.card ≤ n) (ht : ∀ i ∈ s, |term i| ≤ P*T) :
    |∑ i ∈ s, term i| / P ≤ (n:ℝ)*T := by
  rw [div_le_iff₀ hP]
  calc
    _ ≤ ∑ i ∈ s, |term i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, P*T := Finset.sum_le_sum ht
    _ = (s.card:ℝ)*(P*T) := by simp
    _ ≤ (n:ℝ)*(P*T) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg hP.le hT)
    _ = _ := by ring

theorem turn_prefactor (k : ℕ) : ((k:ℝ)+1)*(2*k+1) ≤ 6^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have hk : 0 ≤ (k:ℝ) := by positivity
    have hh : ((k:ℝ)+1+1)*(2*((k:ℝ)+1)+1) ≤ 6*(((k:ℝ)+1)*(2*k+1)) := by nlinarith
    linarith

theorem near_geometric (p k : ℕ) (T F : ℝ) (hp : 0 < p) (hT : 0 ≤ T)
    (hF : 0 ≤ F) (hfall : F ≤ (2/(p:ℝ))^(2*k)) :
    ((k:ℝ)+1)*(2*k+1)*((2*p).choose k:ℝ)*T^k*F ≤ (48*T/(p:ℝ))^k := by
  have hc : ((2*p).choose k:ℝ) ≤ ((2:ℝ)*p)^k := by
    exact_mod_cast Nat.choose_le_pow (2*p) k
  calc
    _ ≤ 6^k * ((2:ℝ)*p)^k * T^k * (2/(p:ℝ))^(2*k) := by
      gcongr
      exact turn_prefactor k
    _ = _ := by
      rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      have hpn : (p:ℝ) ≠ 0 := by positivity
      field_simp
      <;> ring

theorem forcing_uniform (β R : ℝ) (h : 1 < β*R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, β^2*(p:ℝ)*(2*p-1)/(β*R)^(2*p) ≤ C := by
  let x := (β*R)^2-1
  have hx : 0 < x := by dsimp [x]; nlinarith
  refine ⟨β^2 + 6*β^2/x^2, by positivity, ?_⟩
  intro p
  have hbase : 0 < β*R := by linarith
  by_cases hp : p < 2
  · interval_cases p
    · simp
      positivity
    · norm_num
      have hh : β^2 / (β*R)^2 ≤ β^2 := div_le_self (sq_nonneg β) (by nlinarith)
      exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have hp2 : 2 ≤ p := by omega
    have hc : ((p.choose 2:ℕ):ℝ) = (p:ℝ)*(p-1)/2 := by
      have he := Nat.choose_two_right p
      have h2 : (2:ℕ) ∣ p*(p-1) := by exact (even_iff_two_dvd.mp (Nat.even_mul_pred_self p))
      have hh := Nat.div_mul_cancel h2
      rw [← he] at hh
      have hhR : ((p.choose 2:ℕ):ℝ)*2 = (p:ℝ)*((p-1:ℕ):ℝ) := by exact_mod_cast hh
      rw [Nat.cast_sub (by omega : 1 ≤ p)] at hhR
      exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).2 (by simpa using hhR)
    have hpow : (p:ℝ)*(p-1)*x^2/2 ≤ (β*R)^(2*p) := by
      rw [pow_mul, show (β*R)^2=1+x by dsimp [x]; ring, add_pow]
      have hsum : (∑ i ∈ range (p+1), (1:ℝ)^i*x^(p-i)*(p.choose i:ℝ)) ≥
          (1:ℝ)^(p-2)*x^(p-(p-2))*(p.choose (p-2):ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ => (1:ℝ)^i*x^(p-i)*(p.choose i:ℝ)) (fun i _ => by positivity) (mem_range.mpr (by omega))
      rw [one_pow, show p-(p-2)=2 by omega, one_mul, Nat.choose_symm (by omega : 2 ≤ p), hc] at hsum
      nlinarith
    have hnum : β^2*(p:ℝ)*(2*p-1) ≤ (6*β^2/x^2)*(β*R)^(2*p) := by
      have hc0 : 0 ≤ 6*β^2/x^2 := by positivity
      have ht := mul_le_mul_of_nonneg_left hpow hc0
      have he : (6*β^2/x^2)*((p:ℝ)*(p-1)*x^2/2) = 3*β^2*p*(p-1) := by field_simp; ring
      rw [he] at ht
      have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp2
      nlinarith [mul_nonneg (sq_nonneg β) (mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hpR))]
    exact ((div_le_iff₀ (by positivity : 0 < (β*R)^(2*p))).mpr hnum).trans (by linarith [sq_nonneg β])

#print axioms finite_jacobian_majorant
#print axioms turn_prefactor
#print axioms near_geometric
#print axioms forcing_uniform
end
end Lanzarini.Originality05C
