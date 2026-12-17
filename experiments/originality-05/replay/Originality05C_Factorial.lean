import Mathlib
namespace Lanzarini.Originality05C
open Finset
noncomputable section

theorem factorial_ratio_prefix (p k m : ℕ) (hp : 0 < p) (hk : k < p)
    (hm : m ≤ k) (hm2 : 2*m ≤ p) :
    (((p-k-1).factorial:ℝ)/((p-1).factorial:ℝ))^2 ≤
      (2/(p:ℝ))^(2*m) := by
  let Q : ℕ → ℝ := fun i => ((p-1-i:ℕ):ℝ)
  have he : (((p-1).factorial:ℕ):ℝ) =
      (((p-k-1).factorial:ℕ):ℝ) * ∏ i ∈ range k, Q i := by
    have hh := Nat.factorial_mul_descFactorial (n:=p-1) (k:=k) (by omega)
    rw [Nat.descFactorial_eq_prod_range, show p-1-k=p-k-1 by omega] at hh
    dsimp [Q]
    exact_mod_cast hh.symm
  have hQ (i : ℕ) (hi : i < k) : 1 ≤ Q i := by
    dsimp [Q]
    exact_mod_cast (show 1 ≤ p-1-i by omega)
  have hfirst : ((p:ℝ)/2)^m ≤ ∏ i ∈ range m, Q i := by
    calc
      _ = ∏ _i ∈ range m, (p:ℝ)/2 := by simp [div_pow]
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro i hi
        have hi' := mem_range.mp hi
        have hcast : (p:ℝ) ≤ 2*Q i := by
          dsimp [Q]
          exact_mod_cast (show p ≤ 2*(p-1-i) by omega)
        linarith
  have hrest : (∏ i ∈ range m, Q i) ≤ ∏ i ∈ range k, Q i :=
    calc
      _ ≤ ∏ i ∈ range k, (if i < m then Q i else 1) := by
        rw [← Finset.prod_filter]
        apply le_of_eq
        congr 1
        ext i
        simp
        omega
      _ ≤ _ := by
        apply Finset.prod_le_prod
        · intro i hi
          split <;> positivity
        · intro i hi
          split
          · rfl
          · exact hQ i (mem_range.mp hi)
  have hpow := hfirst.trans hrest
  have hpos : 0 < (∏ i ∈ range k, Q i) :=
    Finset.prod_pos (fun i hi => by linarith [hQ i (mem_range.mp hi)])
  have hratio : ((p-k-1).factorial:ℝ)/((p-1).factorial:ℝ) =
      1/(∏ i ∈ range k, Q i) := by
    rw [he]
    have hn : ((p-k-1).factorial:ℝ) ≠ 0 := by positivity
    field_simp
  rw [hratio, show 2*m=m*2 by omega, pow_mul]
  have h1 : 0 < ((p:ℝ)/2)^m := by positivity
  have hh : 1/(∏ i ∈ range k,Q i) ≤ (2/(p:ℝ))^m := by
    have h := one_div_le_one_div_of_le h1 hpow
    rw [← one_div_pow, one_div_div] at h
    exact h
  exact pow_le_pow_left₀ (by positivity) hh 2
#print axioms factorial_ratio_prefix
end
end Lanzarini.Originality05C
