import P87_8zd_Physical
import P87_8y_MatrixWalkExpansion
namespace Lanzarini
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1500000

theorem originality05C_phase_binomial (p k : ℕ) (hk : k ≤ 2*p) :
    (((2*p).factorial : ℂ) * p878zb_phase k (2*p-k)) =
      (-1:ℂ)^(p+k) * ((2*p).choose k : ℂ) := by
  have he : Complex.I^k * (-Complex.I)^(2*p-k) = (-1:ℂ)^(p+k) := by
    have hi : Complex.I^k = (-1:ℂ)^k * (-Complex.I)^k := by
      rw [← mul_pow]; simp
    rw [hi, mul_assoc, ← pow_add, show k+(2*p-k)=2*p by omega, pow_mul]
    norm_num [Complex.I_sq, ← pow_add, Nat.add_comm]
  unfold p878zb_phase
  rw [Complex.star_def,map_div₀,map_pow,map_neg,Complex.conj_I,neg_neg,map_natCast,
    div_mul_div_comm,he]
  have hc : (((2*p).choose k : ℂ) * (k.factorial:ℂ) * ((2*p-k).factorial:ℂ)) =
      ((2*p).factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [← hc]
  have h1 : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : ((2*p-k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*p-k)
  field_simp
  <;> ring

theorem originality05C_raw_leibniz (N p : ℕ) (b : Fin N → ℝ) (z : Fin N) :
    iteratedDeriv (2*p) (p878zd_K N (fun _ => 0) b z) 0 =
      (∑ k ∈ Finset.range (2*p+1), ∑ i : Fin N,
      (i.val:ℂ)* ((-1:ℂ)^(p+k) * ((2*p).choose k:ℂ)) *
        p878zd_U (jacobiComplex N (fun _ => 0) b) z i k (2*p-k)).re := by
  have h := p878zd_K_deriv N (fun _ => 0) b z (2*p)
  have hn : ((2*p).factorial:ℝ) ≠ 0 := by positivity
  have hraw := (eq_div_iff hn).mp h
  rw [← hraw]
  unfold p878zd_Kcoeff
  have hre (v : ℂ) : v.re * ((2*p).factorial:ℝ) =
      (((2*p).factorial:ℂ) * v).re := by simp [Complex.mul_re, mul_comm]
  rw [hre]
  -- distribute the factorial into the two finite sums
  simp only [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  rw [← originality05C_phase_binomial p k (by have hh := Finset.mem_range.mp hk; omega)]
  ring

theorem originality05C_walk_pair (N k l : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
    (z i : Fin N) :
    p878zd_U A z i k l =
      ∑ u : Fin k → Fin N, ∑ v : Fin l → Fin N,
        star (p878y_pathTerm A z k i u) * p878y_pathTerm A z l i v := by
  unfold p878zd_U
  rw [p878y_matrix_power_walk_expansion A z i k,
    p878y_matrix_power_walk_expansion A z i l, star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]

#print axioms originality05C_phase_binomial
#print axioms originality05C_raw_leibniz
#print axioms originality05C_walk_pair
end
end Lanzarini
