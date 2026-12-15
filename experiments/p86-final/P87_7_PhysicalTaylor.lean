import P87_6_Locality
open scoped BigOperators ENNReal
namespace Lanzarini
noncomputable section

theorem p877_inner_double (f g : ℕ → p871_L2)
    (hf : Summable (fun k => ‖f k‖)) (hg : Summable (fun k => ‖g k‖)) :
    inner ℂ (∑' k, f k) (∑' k, g k) =
      ∑' pq : ℕ × ℕ, inner ℂ (f pq.1) (g pq.2) := by
  have hf' : Summable f := hf.of_norm
  have hg' : Summable g := hg.of_norm
  have hs : Summable (fun pq : ℕ × ℕ => inner ℂ (f pq.1) (g pq.2)) :=
    (hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
      (fun pq => norm_inner_le_norm (f pq.1) (g pq.2))
  rw [hs.tsum_prod]
  have houter := ((innerSL ℂ (∑' k, f k))).hasSum hg'.hasSum
  -- sum in first variable, using conjugate-linear map
  let L : p871_L2 →L⋆[ℂ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ (∑' k, g k)).comp (innerSL ℂ)
  have hh := L.hasSum hf'.hasSum
  have hrow (p : ℕ) : (∑' q, inner ℂ (f p) (g q)) =
      inner ℂ (f p) (∑' k, g k) :=
    ((innerSL ℂ (f p)).hasSum hg'.hasSum).tsum_eq
  simp_rw [hrow]
  exact hh.tsum_eq.symm

#print axioms p877_inner_double

theorem p877_inner_antidiagonal (f g : ℕ → p871_L2)
    (hf : Summable (fun k => ‖f k‖)) (hg : Summable (fun k => ‖g k‖)) :
    HasSum (fun d : ℕ => ∑ pq ∈ Finset.antidiagonal d, inner ℂ (f pq.1) (g pq.2))
      (inner ℂ (∑' k, f k) (∑' k, g k)) := by
  have hs : Summable (fun pq : ℕ × ℕ => inner ℂ (f pq.1) (g pq.2)) :=
    (hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
      (fun pq => norm_inner_le_norm (f pq.1) (g pq.2))
  rw [p877_inner_double f g hf hg]
  have h := hs.hasSum.tsum_fiberwise (fun pq : ℕ × ℕ => pq.1 + pq.2)
  convert h using 1
  funext d
  let s := Finset.antidiagonal d
  let P : ℕ × ℕ → Prop := fun pq => pq.1 + pq.2 = d
  have he : ∀ pq : ℕ × ℕ, pq ∈ s ↔ P pq := fun pq => Finset.mem_antidiagonal
  letI : Fintype {pq // P pq} := Fintype.ofFinset s he
  change _ = ∑' pq : {pq // P pq}, inner ℂ (f pq.val.1) (g pq.val.2)
  rw [tsum_fintype]
  exact Finset.sum_subtype s he _

#print axioms p877_inner_antidiagonal

theorem p877_weighted_abs (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m : ℕ) :
    Summable (fun k => ‖p875_weightedTerm a b m k z‖) := by
  have hq : 0 ≤ 3*C*‖z‖ := by positivity
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (p875_poly_geometric (3*C*‖z‖) hq hz (m+1))
  intro k
  unfold p875_weightedTerm
  rw [norm_smul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hf : ‖(k.factorial:ℂ)‖ = (k.factorial:ℝ) := by simp
  rw [hf]
  calc
    _ ≤ (‖z‖^k/(k.factorial:ℝ)) * (((k:ℝ)+1)^m * p871_mass (p871_power a b k) k) :=
      mul_le_mul_of_nonneg_left (p875_weightedPower_norm a b m k) (by positivity)
    _ ≤ (‖z‖^k/(k.factorial:ℝ)) * (((k:ℝ)+1)^m * ((3*C)^k*((k+1).factorial:ℝ))) := by
      gcongr
      exact p871_mass_factorial a b C hC.le ha hb k
    _ = _ := by
      rw [Nat.factorial_succ]
      push_cast
      rw [pow_succ ((k:ℝ)+1), mul_pow]
      field_simp [show (k.factorial:ℝ) ≠ 0 by positivity]
      <;> ring


theorem p877_weighted_cauchy (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m : ℕ) :
    HasSum (fun d : ℕ => ∑ pq ∈ Finset.antidiagonal d,
      inner ℂ (p875_weightedTerm a b 0 pq.1 z) (p875_weightedTerm a b m pq.2 z))
      (inner ℂ (∑' k, p875_weightedTerm a b 0 k z)
        (∑' k, p875_weightedTerm a b m k z)) :=
  by
    let f : ℕ → p871_L2 := fun k => p875_weightedTerm a b 0 k z
    let g : ℕ → p871_L2 := fun k => p875_weightedTerm a b m k z
    change HasSum (fun d : ℕ => ∑ pq ∈ Finset.antidiagonal d, inner ℂ (f pq.1) (g pq.2)) (inner ℂ (∑' k, f k) (∑' k, g k))
    have hf : Summable (fun k => ‖f k‖) := p877_weighted_abs a b C hC ha hb z hz 0
    have hg : Summable (fun k => ‖g k‖) := p877_weighted_abs a b C hC ha hb z hz m
    exact p877_inner_antidiagonal f g hf hg

theorem p877_shifted_moment (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m : ℕ) :
    inner ℂ (∑' k, p875_weightedTerm a b 0 k z)
        (∑' k, p875_weightedTerm a b m k z) =
      ((∑' n : ℕ, p875_weight m n * ‖p873_series a b z 0 n‖^2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
  congr 1
  funext n
  rw [p875_weighted_coordinate a b C hC ha hb z hz 0 n,
    p875_weighted_coordinate a b C hC ha hb z hz m n]
  simp only [p875_weight, pow_zero, Complex.ofReal_one, one_mul, RCLike.inner_apply]
  push_cast
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

#print axioms p877_weighted_abs
#print axioms p877_weighted_cauchy
#print axioms p877_shifted_moment

def p877_number (m n : ℕ) : ℝ := (n:ℝ)^m

def p877_numberedPower (a b : ℕ → ℝ) (m k : ℕ) : p871_L2 :=
  ⟨fun n => (p877_number m n : ℂ) * p871_power a b k n,
    p871_finite_mem _ k (by intro n hn; rw [p871_power_support a b k n hn, mul_zero])⟩

theorem p877_numberedPower_sum (a b : ℕ → ℝ) (m k : ℕ) :
    p877_numberedPower a b m k =
      ∑ n ∈ Finset.range (k+1), lp.single (2 : ℝ≥0∞) n
        ((p877_number m n : ℂ) * p871_power a b k n) := by
  apply lp.ext
  funext n
  simp only [p877_numberedPower, lp.coeFn_sum, lp.coeFn_single,
    Finset.sum_apply, Finset.sum_pi_single]
  split_ifs with hn
  · rfl
  · have hh : k < n := by
      simp only [Finset.mem_range] at hn
      omega
    rw [p871_power_support a b k n hh, mul_zero]

theorem p877_numberedPower_norm (a b : ℕ → ℝ) (m k : ℕ) :
    ‖p877_numberedPower a b m k‖ ≤ ((k:ℝ)+1)^m * p871_mass (p871_power a b k) k := by
  let f : ℕ → p871_L2 := fun n => lp.single (2 : ℝ≥0∞) n
    ((p877_number m n : ℂ) * p871_power a b k n)
  have he : p877_numberedPower a b m k = ∑ n ∈ Finset.range (k+1), f n :=
    p877_numberedPower_sum a b m k
  have hn : ‖∑ n ∈ Finset.range (k+1), f n‖ ≤ ∑ n ∈ Finset.range (k+1), ‖f n‖ :=
    norm_sum_le (s := Finset.range (k+1)) f
  have hm : (∑ n ∈ Finset.range (k+1), ‖f n‖) =
      ∑ n ∈ Finset.range (k+1), p877_number m n * ‖p871_power a b k n‖ := by
    apply Finset.sum_congr rfl
    intro n _
    have hp : 0 < (2 : ℝ≥0∞) := by norm_num
    have hh := lp.norm_single (E := fun _ : ℕ => ℂ) hp n
      ((p877_number m n : ℂ) * p871_power a b k n)
    have hnon : 0 ≤ p877_number m n := by unfold p877_number; positivity
    change ‖f n‖ = _
    change ‖f n‖ = _ at hh
    rw [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
  have hbound : (∑ n ∈ Finset.range (k+1), p877_number m n * ‖p871_power a b k n‖) ≤
      ((k:ℝ)+1)^m * p871_mass (p871_power a b k) k := by
    unfold p871_mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hmem
    have hn' : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold p877_number
    have hc : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast hn'
    gcongr
    linarith
  rw [he]
  exact hn.trans (hm.le.trans hbound)

def p877_numberedTerm (a b : ℕ → ℝ) (m k : ℕ) (z : ℂ) : p871_L2 :=
  (((-Complex.I*z)^k/(k.factorial:ℂ)) • p877_numberedPower a b m k)

theorem p877_numbered_summable (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m : ℕ) :
    Summable (fun k => p877_numberedTerm a b m k z) := by
  have hq : 0 ≤ 3*C*‖z‖ := by positivity
  apply (p875_poly_geometric (3*C*‖z‖) hq hz (m+1)).of_norm_bounded
  intro k
  unfold p877_numberedTerm
  rw [norm_smul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hf : ‖(k.factorial:ℂ)‖ = (k.factorial:ℝ) := by simp
  rw [hf]
  calc
    _ ≤ (‖z‖^k/(k.factorial:ℝ)) * (((k:ℝ)+1)^m * p871_mass (p871_power a b k) k) :=
      mul_le_mul_of_nonneg_left (p877_numberedPower_norm a b m k) (by positivity)
    _ ≤ (‖z‖^k/(k.factorial:ℝ)) * (((k:ℝ)+1)^m * ((3*C)^k*((k+1).factorial:ℝ))) := by
      gcongr
      exact p871_mass_factorial a b C hC.le ha hb k
    _ = _ := by
      rw [Nat.factorial_succ]
      push_cast
      rw [pow_succ ((k:ℝ)+1), mul_pow]
      field_simp [show (k.factorial:ℝ) ≠ 0 by positivity]
      <;> ring

theorem p877_numbered_abs (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m : ℕ) :
    Summable (fun k => ‖p877_numberedTerm a b m k z‖) := by
  have hq : 0 ≤ 3*C*‖z‖ := by positivity
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (p875_poly_geometric (3*C*‖z‖) hq hz (m+1))
  intro k
  unfold p877_numberedTerm
  rw [norm_smul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have hf : ‖(k.factorial:ℂ)‖ = (k.factorial:ℝ) := by simp
  rw [hf]
  calc
    _ ≤ (‖z‖^k/(k.factorial:ℝ)) * (((k:ℝ)+1)^m * p871_mass (p871_power a b k) k) :=
      mul_le_mul_of_nonneg_left (p877_numberedPower_norm a b m k) (by positivity)
    _ ≤ (‖z‖^k/(k.factorial:ℝ)) * (((k:ℝ)+1)^m * ((3*C)^k*((k+1).factorial:ℝ))) := by
      gcongr
      exact p871_mass_factorial a b C hC.le ha hb k
    _ = _ := by
      rw [Nat.factorial_succ]
      push_cast
      rw [pow_succ ((k:ℝ)+1), mul_pow]
      field_simp [show (k.factorial:ℝ) ≠ 0 by positivity]
      <;> ring

theorem p877_numbered_coordinate (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m n : ℕ) :
    (∑' k, p877_numberedTerm a b m k z) n =
      (p877_number m n : ℂ) * p873_series a b z 0 n := by
  have hw := (p875_eval n).hasSum (p877_numbered_summable a b C hC ha hb z hz m).hasSum
  have hu := (p875_eval n).hasSum (p871_analytic_series a b C hC ha hb z hz).hasSum
  have he := (hu.mul_left (p877_number m n : ℂ))
  have heq : (fun k => p875_eval n (p877_numberedTerm a b m k z)) =
      (fun k => (p877_number m n : ℂ) *
        p875_eval n (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b k)) := by
    funext k
    change ((-Complex.I*z)^k/(k.factorial:ℂ)) *
      ((p877_number m n : ℂ) * p871_power a b k n) = _
    change _ = (p877_number m n : ℂ) *
      (((-Complex.I*z)^k/(k.factorial:ℂ)) * p871_power a b k n)
    ring
  rw [heq] at hw
  exact hw.unique he

theorem p877_numbered_cauchy (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m : ℕ) :
    HasSum (fun d : ℕ => ∑ pq ∈ Finset.antidiagonal d,
      inner ℂ (p877_numberedTerm a b 0 pq.1 z) (p877_numberedTerm a b m pq.2 z))
      (inner ℂ (∑' k, p877_numberedTerm a b 0 k z)
        (∑' k, p877_numberedTerm a b m k z)) :=
  by
    let f : ℕ → p871_L2 := fun k => p877_numberedTerm a b 0 k z
    let g : ℕ → p871_L2 := fun k => p877_numberedTerm a b m k z
    change HasSum (fun d : ℕ => ∑ pq ∈ Finset.antidiagonal d, inner ℂ (f pq.1) (g pq.2)) (inner ℂ (∑' k, f k) (∑' k, g k))
    have hf : Summable (fun k => ‖f k‖) := p877_numbered_abs a b C hC ha hb z hz 0
    have hg : Summable (fun k => ‖g k‖) := p877_numbered_abs a b C hC ha hb z hz m
    exact p877_inner_antidiagonal f g hf hg

theorem p877_physical_moment (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m : ℕ) :
    inner ℂ (∑' k, p877_numberedTerm a b 0 k z)
        (∑' k, p877_numberedTerm a b m k z) =
      ((∑' n : ℕ, p877_number m n * ‖p873_series a b z 0 n‖^2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
  congr 1
  funext n
  rw [p877_numbered_coordinate a b C hC ha hb z hz 0 n,
    p877_numbered_coordinate a b C hC ha hb z hz m n]
  simp only [p877_number, pow_zero, Complex.ofReal_one, one_mul, RCLike.inner_apply]
  push_cast
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl


#print axioms p877_numberedPower_sum
#print axioms p877_numberedPower_norm
#print axioms p877_numbered_summable
#print axioms p877_numbered_abs
#print axioms p877_numbered_coordinate
#print axioms p877_numbered_cauchy
#print axioms p877_physical_moment

theorem p877_moment_hasSum (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (j : ℕ) :
    HasSum (fun d : ℕ => ∑ pq ∈ Finset.antidiagonal d,
      inner ℂ (p877_numberedTerm a b 0 pq.1 z) (p877_numberedTerm a b j pq.2 z))
      ((∑' n : ℕ, (n:ℝ)^j * ‖p873_series a b z 0 n‖^2 : ℝ) : ℂ) := by
  have h := p877_numbered_cauchy a b C hC ha hb z hz j
  rw [p877_physical_moment a b C hC ha hb z hz j] at h
  exact h

theorem p877_inner_term_finite (a b : ℕ → ℝ) (j p q d : ℕ) (hp : p ≤ d)
    (t : ℝ) :
    inner ℂ (p877_numberedTerm a b 0 q (t:ℂ)) (p877_numberedTerm a b j p (t:ℂ)) =
    ∑ n ∈ Finset.range (d+1),
      inner ℂ ((p877_numberedTerm a b 0 q (t:ℂ)) n)
        ((p877_numberedTerm a b j p (t:ℂ)) n) := by
  rw [lp.inner_eq_tsum]
  apply tsum_eq_sum
  intro n hn
  have hnp : p < n := by
    simp only [Finset.mem_range] at hn
    omega
  have h0 : (p877_numberedTerm a b j p (t:ℂ)) n = 0 := by
    change ((-Complex.I*(t:ℂ))^p/(p.factorial:ℂ)) *
      ((p877_number j n : ℂ) * p871_power a b p n) = 0
    rw [p871_power_support a b p n hnp, mul_zero, mul_zero]
  rw [h0, inner_zero_right]

#print axioms p877_moment_hasSum
#print axioms p877_inner_term_finite


theorem p877_coordinate_product (a b : ℕ → ℝ) (j p q n : ℕ) (t : ℝ) :
    inner ℂ ((p877_numberedTerm a b 0 q (t:ℂ)) n)
      ((p877_numberedTerm a b j p (t:ℂ)) n) =
    ((-Complex.I)^p * Complex.I^q / ((p.factorial:ℂ)*(q.factorial:ℂ))) *
      (t:ℂ)^(p+q) * ((n:ℂ)^j * (p871_power a b p n * star (p871_power a b q n))) := by
  rw [RCLike.inner_apply]
  change (((-Complex.I*(t:ℂ))^p/(p.factorial:ℂ)) *
    ((p877_number j n : ℂ) * p871_power a b p n)) *
    star (((( -Complex.I*(t:ℂ))^q/(q.factorial:ℂ)) *
    ((p877_number 0 n : ℂ) * p871_power a b q n))) = _
  simp only [p877_number, pow_zero, Complex.ofReal_one, one_mul, star_mul, star_div₀,
    star_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg, Complex.conj_ofReal,
    map_natCast, mul_pow, pow_add, Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

#print axioms p877_coordinate_product


theorem p877_degree_coeff (a b : ℕ → ℝ) (j d : ℕ) (t : ℝ) :
    (∑ pq ∈ Finset.antidiagonal d,
      inner ℂ (p877_numberedTerm a b 0 pq.1 (t:ℂ)) (p877_numberedTerm a b j pq.2 (t:ℂ))) =
      p876_coeff (p871_power a b) j d * (t:ℂ)^d := by
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun pq =>
    inner ℂ (p877_numberedTerm a b 0 pq.1 (t:ℂ)) (p877_numberedTerm a b j pq.2 (t:ℂ)))]
  change (∑ pq ∈ Finset.antidiagonal d,
    inner ℂ (p877_numberedTerm a b 0 pq.2 (t:ℂ)) (p877_numberedTerm a b j pq.1 (t:ℂ))) = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => inner ℂ (p877_numberedTerm a b 0 q (t:ℂ)) (p877_numberedTerm a b j p (t:ℂ))) d]
  unfold p876_coeff
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [p877_inner_term_finite a b j p (d-p) d hp']
  simp_rw [p877_coordinate_product, Nat.add_sub_of_le hp']
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem p877_physical_coeff_hasSum (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) (j : ℕ) :
    HasSum (fun d : ℕ => p876_coeff (p871_power a b) j d * (t:ℂ)^d)
      ((∑' n : ℕ, (n:ℝ)^j * ‖p873_series a b (t:ℂ) 0 n‖^2 : ℝ) : ℂ) := by
  have h := p877_moment_hasSum a b C hC ha hb (t:ℂ) ht j
  simp_rw [p877_degree_coeff] at h
  exact h

#print axioms p877_degree_coeff
#print axioms p877_physical_coeff_hasSum


theorem p877_tail_bound (c : ℕ → ℂ) (R : ℝ) (hR : 0 < R)
    (h : Summable (fun k => ‖c k * (R:ℂ)^k‖)) (L : ℕ)
    (t : ℝ) (ht : |t| ≤ R) :
    ‖∑' k : ℕ, c (k+L) * (t:ℂ)^(k+L)‖ ≤
      (|t|/R)^L * (∑' k : ℕ, ‖c (k+L) * (R:ℂ)^(k+L)‖) := by
  let v : ℕ → ℝ := fun k => ‖c (k+L) * (R:ℂ)^(k+L)‖
  let u : ℕ → ℂ := fun k => c (k+L) * (t:ℂ)^(k+L)
  let A : ℝ := (|t|/R)^L
  have hv : Summable v := (summable_nat_add_iff L).2 h
  have hb (k : ℕ) : ‖u k‖ ≤ A * v k := by
    have hq : 0 ≤ |t|/R := div_nonneg (abs_nonneg _) hR.le
    have hq1 : |t|/R ≤ 1 := (div_le_one hR).2 ht
    have hpow : (|t|/R)^k ≤ 1 := pow_le_one₀ hq hq1
    have he : |t| = (|t|/R)*R := by field_simp
    dsimp [u,v,A]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
    calc
      ‖c (k+L)‖ * |t|^(k+L) =
          (|t|/R)^k * ((|t|/R)^L * (‖c (k+L)‖ * R^(k+L))) := by
        conv_lhs => rw [he, mul_pow, pow_add (|t|/R)]
        ring
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right hpow (show 0 ≤ (|t|/R)^L * (‖c (k+L)‖ * R^(k+L)) by positivity)
  have hw : Summable (fun k => A * v k) := hv.mul_left A
  have hu : Summable (fun k => ‖u k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hw
  calc
    ‖∑' k, u k‖ ≤ ∑' k, ‖u k‖ := norm_tsum_le_tsum_norm hu
    _ ≤ ∑' k, A * v k := hu.tsum_le_tsum hb hw
    _ = _ := tsum_mul_left

#print axioms p877_tail_bound


theorem p877_physical_remainder (a b : ℕ → ℝ) (C R : ℝ) (hC : 0 < C)
    (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : |t| ≤ R) (j L : ℕ) :
    ‖((∑' n : ℕ, (n:ℝ)^j * ‖p873_series a b (t:ℂ) 0 n‖^2 : ℝ) : ℂ) -
        ∑ k ∈ Finset.range L, p876_coeff (p871_power a b) j k * (t:ℂ)^k‖ ≤
      (|t|/R)^L * (∑' k : ℕ, ‖p876_coeff (p871_power a b) j (k+L) * (R:ℂ)^(k+L)‖) := by
  let c : ℕ → ℂ := fun k => p876_coeff (p871_power a b) j k
  have htC : 3*C*‖(t:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at hCR
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_lt hCR
  have hs := p877_physical_coeff_hasSum a b C hC ha hb t htC j
  have hr := p877_physical_coeff_hasSum a b C hC ha hb R hCR j
  have he := sum_add_tsum_nat_add L hs.summable
  rw [hs.tsum_eq] at he
  have hh : ((∑' n : ℕ, (n:ℝ)^j * ‖p873_series a b (t:ℂ) 0 n‖^2 : ℝ) : ℂ) -
      ∑ k ∈ Finset.range L, c k * (t:ℂ)^k = ∑' k : ℕ, c (k+L) * (t:ℂ)^(k+L) := by
    exact sub_eq_of_eq_add (by simpa [c,add_comm] using he.symm)
  change ‖_ - ∑ k ∈ Finset.range L, c k * (t:ℂ)^k‖ ≤ _
  rw [hh]
  exact p877_tail_bound c R hR hr.summable.norm L t ht

theorem p877_normalization_bound (F V P t A c : ℝ) (L : ℕ)
    (ht : t ≠ 0) (hc : 0 < c) (hA : 0 ≤ A)
    (hV : c*|t|^2 ≤ V)
    (hF : |F - P*V| ≤ A*|t|^(L+2)) :
    |F/V-P| ≤ (A/c)*|t|^L := by
  have ht2 : 0 < |t|^2 := pow_pos (abs_pos.mpr ht) _
  have hV0 : 0 < V := (mul_pos hc ht2).trans_le hV
  have he : F/V-P = (F-P*V)/V := by
    field_simp
  rw [he, abs_div, abs_of_pos hV0]
  apply (div_le_iff₀ hV0).2
  calc
    |F-P*V| ≤ A*|t|^(L+2) := hF
    _ = ((A/c)*|t|^L)*(c*|t|^2) := by
      rw [pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)

#print axioms p877_physical_remainder
#print axioms p877_normalization_bound

end
end Lanzarini
