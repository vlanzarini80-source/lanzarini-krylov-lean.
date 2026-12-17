import Originality05D_Final
namespace Lanzarini.Originality06
open Finset
open Originality05C Originality05D
noncomputable section

theorem forcing_explicit (β R : ℝ) (h : 1 < β*R) (p : ℕ) :
    β^2*(p:ℝ)*(2*p-1)/(β*R)^(2*p) ≤ β^2 + 6*β^2/((β*R)^2-1)^2 := by
  let x := (β*R)^2-1
  have hx : 0 < x := by dsimp [x]; nlinarith
  change _ ≤ β^2 + 6*β^2/x^2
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

def rowMajorant (T : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, rowTerm T (n+1) (i+1)

theorem physical_factorial_explicit_upper (A β : ℝ) (hβ : 0<β) (hβA : β≤A) :
    ∃ M : ℝ, 0≤M ∧ ∀ R : ℝ, 1<β*R →
      ∀ b d : ℕ→ℝ, p878zl_admissible A β p878zk_flat b →
        p878zl_admissible A β p878zk_flat d → ∀ n : ℕ,
          factWeight n*|b (n+1)-d (n+1)| ≤
            (M*(1+6/((β*R)^2-1)^2))*originality02_KDist R b d := by
  let T := (A/β)^2
  have hT : 1≤T := by
    have hh : 1≤A/β := (le_div_iff₀ hβ).mpr (by simpa using hβA)
    dsimp [T]
    nlinarith
  obtain ⟨N,hN⟩ := row_contraction T hT
  let B := rowMajorant T
  have hB : ∀ n, 0≤B n := by
    intro n
    dsimp [B,rowMajorant,rowTerm]
    exact sum_nonneg (fun _ _ => by positivity)
  have hTail : ∀ n ≥ N, B n≤1/2 := by
    intro n hn
    simpa [B,rowMajorant] using hN (n+1) (by omega)

  obtain ⟨C,hC,htri⟩ := triangular_uniform B 1 N (by norm_num) hB hTail
  refine ⟨C*β/2,by positivity,?_⟩
  intro R hR b d hb hd n
  let Y := β^2+6*β^2/((β*R)^2-1)^2
  have hY : 0≤Y := by dsimp [Y]; positivity
  let D := originality02_KDist R b d
  have hR0 : 0≤R := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hβ.le h.le; linarith
  have hD : 0≤D := observation_nonneg A β R hβ hR0 b d hb hd
  have hw := htri (Y*D) (weightedX b d) (weightedY b d) (weightedL b d)
    (mul_nonneg hY hD)
    (fun p => by
      rw [one_mul]
      exact (weightedY_bound A β R hβ hR b d hb hd p).trans
        (mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_add,Nat.cast_one] using forcing_explicit β R hR (p+1)) hD))
    (fun p => weighted_row_bound T (weightedL b d) p (weightedL_bound A β hβ b d hb hd p))
    (normalized_secant A β hβ b d hb hd) n
  unfold weightedX at hw
  rw [abs_mul,abs_of_pos (factWeight_pos n),←mul_assoc] at hw
  have he := squared_to_ordinary β (b (n+1)) (d (n+1)) (factWeight n) D (C*Y)
    hβ (hb.2.2 (n+1)).1 (hd.2.2 (n+1)).1 (factWeight_pos n).le hw
  have hh : C*Y/(2*β) = C*β/2*(1+6/((β*R)^2-1)^2) := by
    dsimp [Y]
    field_simp
    <;> ring
  rwa [hh] at he

#print axioms forcing_explicit
#print axioms physical_factorial_explicit_upper
end
end Lanzarini.Originality06
