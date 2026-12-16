import P87_8za_GaugePower
import P87_5_Weighted
set_option maxHeartbeats 2000000
open Filter
open scoped BigOperators ENNReal Topology
namespace Lanzarini
noncomputable section

-- The growth-bound enlargement is explicit and works for any real shift.
theorem p878za_gauge_growth (a : ℕ → ℝ) (C d : ℝ)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1)) (hC : 0 ≤ C) :
    ∀ n : ℕ, |a n+d| ≤ (C+|d|)*((n:ℝ)+1) := by
  intro n
  calc
    |a n+d| ≤ |a n|+|d| := abs_add_le .. 
    _ ≤ C*((n:ℝ)+1)+|d| := add_le_add_right (ha n) _
    _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg d) (Nat.cast_nonneg (α:=ℝ) n)]

def p878za_coordinateTerm (a b : ℕ → ℝ) (z : ℂ) (n k : ℕ) : ℂ :=
  ((-Complex.I*z)^k/(k.factorial:ℂ)) * p871_power a b k n

theorem p878za_coordinate_abs_summable (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (z : ℂ)
    (hz : 3*C*‖z‖ < 1) (n : ℕ) :
    Summable (fun k : ℕ => ‖p878za_coordinateTerm a b z n k‖) := by
  let q := 3*C*‖z‖
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [q]; positivity)]; exact hz
  have hs : Summable (fun k : ℕ => ((k:ℝ)+1)*q^k) := by
    convert summable_choose_mul_geometric_of_norm_lt_one 1 hq using 1
    funext k
    simp [Nat.choose_one_right,Nat.cast_add]
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _ hs
  intro k
  have hn : ‖p871_power a b k n‖ ≤ ‖p871_powerL2 a b k‖ :=
    lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (p871_powerL2 a b k) n
  unfold p878za_coordinateTerm
  rw [norm_mul,norm_div,norm_pow,norm_mul,norm_neg,Complex.norm_I,one_mul]
  have hf : ‖(k.factorial:ℂ)‖ = (k.factorial:ℝ) := by simp
  rw [hf]
  calc
    _ ≤ (‖z‖^k/(k.factorial:ℝ))*((3*C)^k*((k+1).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (hn.trans (p871_norm_factorial a b C hC.le ha hb k)) (by positivity)
    _ = _ := by
      dsimp [q]
      rw [mul_pow,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp [show (k.factorial:ℝ) ≠ 0 by positivity] <;> ring

-- Cauchy-product coefficient derived from the binomial shift, no expected
-- phase coefficient substituted into the original Jacobi recursion.
theorem p878za_gauge_coordinate_convolution (a b : ℕ → ℝ) (d : ℝ)
    (z : ℂ) (n k : ℕ) :
    p878za_coordinateTerm (fun j => a j+d) b z n k =
      ∑ p ∈ Finset.antidiagonal k, p878za_coordinateTerm a b z n p.1 *
        ((-Complex.I*z*(d:ℂ))^p.2/(p.2.factorial:ℂ)) := by
  unfold p878za_coordinateTerm
  rw [p878za_power_gauge_binomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hsum : p.1+p.2=k := Finset.mem_antidiagonal.mp hp
  have hc : ((k.choose p.1 : ℕ):ℂ)*(p.1.factorial:ℂ)*(p.2.factorial:ℂ) =
      (k.factorial:ℂ) := by
    have hh := Nat.add_choose_mul_factorial_mul_factorial p.2 p.1
    rw [Nat.add_comm p.2 p.1,hsum] at hh
    exact_mod_cast (show k.choose p.1 * p.1.factorial * p.2.factorial = k.factorial by
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh)
  have he : (-Complex.I*z)^k = (-Complex.I*z)^p.1*(-Complex.I*z)^p.2 := by rw [←pow_add,hsum]
  rw [he,mul_pow,← hc]
  field_simp [show (p.1.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero p.1,
    show (p.2.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero p.2,
    show (k.choose p.1:ℂ) ≠ 0 by exact_mod_cast (Nat.choose_ne_zero (show p.1 ≤ k by omega))] <;> ring

-- Exact phase of the convergent semi-infinite amplitude on the common disc.
theorem p878za_gauge_series (a b : ℕ → ℝ) (d C : ℝ)
    (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (z : ℂ)
    (hz : 3*(C+|d|)*‖z‖ < 1) (n : ℕ) :
    p873_series (fun j => a j+d) b z 0 n =
      p873_series a b z 0 n * Complex.exp (-Complex.I*z*(d:ℂ)) := by
  have hC' : 0 < C+|d| := by positivity
  have hz0 : 3*C*‖z‖ < 1 := by nlinarith [mul_nonneg (abs_nonneg d) (norm_nonneg z)]
  have hb' (j : ℕ) : |b j| ≤ (C+|d|)*((j:ℝ)+1) := by
    apply (hb j).trans
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg d)
  let f := p878za_coordinateTerm a b z n
  let g : ℕ → ℂ := fun k => (-Complex.I*z*(d:ℂ))^k/(k.factorial:ℂ)
  have hf := p878za_coordinate_abs_summable a b C hC ha hb z hz0 n
  have hg : Summable (fun k => ‖g k‖) := by
    convert Real.summable_pow_div_factorial ‖-Complex.I*z*(d:ℂ)‖ using 1
    funext k
    simp [g,norm_div,norm_pow]
  have hsum1 : HasSum f (p873_series a b z 0 n) := by
    exact (p875_eval n).hasSum (p871_analytic_series a b C hC ha hb z hz0).hasSum
  have hsum2 : HasSum (p878za_coordinateTerm (fun j => a j+d) b z n)
      (p873_series (fun j => a j+d) b z 0 n) := by
    exact (p875_eval n).hasSum
      (p871_analytic_series (fun j => a j+d) b (C+|d|) hC'
        (p878za_gauge_growth a C d ha hC.le) hb' z hz).hasSum
  have hge : (∑' k, g k) = Complex.exp (-Complex.I*z*(d:ℂ)) := by
    rw [Complex.exp_eq_exp_ℂ, congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℂ) (𝔸:=ℂ))]
    apply tsum_congr
    intro k
    simp [g,div_eq_mul_inv,mul_comm]
  rw [←hsum1.tsum_eq,←hsum2.tsum_eq,←hge,
      tsum_mul_tsum_eq_tsum_sum_range hf.of_norm hg.of_norm (hf.mul_norm hg).of_norm]
  apply tsum_congr
  intro k
  rw [p878za_gauge_coordinate_convolution]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i*g j) k

-- Gauge invariance of all physical probability coordinates on the real slice.
theorem p878za_gauge_probability (a b : ℕ → ℝ) (d C : ℝ)
    (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (t : ℝ)
    (ht : 3*(C+|d|)*|t| < 1) (n : ℕ) :
    ‖p873_series (fun j => a j+d) b (t:ℂ) 0 n‖ =
      ‖p873_series a b (t:ℂ) 0 n‖ := by
  have hz : 3*(C+|d|)*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  rw [p878za_gauge_series a b d C hC ha hb (t:ℂ) hz n,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

#print axioms p878za_gauge_growth
#print axioms p878za_coordinate_abs_summable
#print axioms p878za_gauge_coordinate_convolution
#print axioms p878za_gauge_series
#print axioms p878za_gauge_probability
end
end Lanzarini
