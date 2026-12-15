import P87_4_Derivative
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

def p875_weight (m n : ℕ) : ℝ := ((n:ℝ)+1)^m

def p875_weightedPower (a b : ℕ → ℝ) (m k : ℕ) : p871_L2 :=
  ⟨fun n => (p875_weight m n : ℂ) * p871_power a b k n,
    p871_finite_mem _ k (by intro n hn; rw [p871_power_support a b k n hn, mul_zero])⟩

theorem p875_weightedPower_sum (a b : ℕ → ℝ) (m k : ℕ) :
    p875_weightedPower a b m k =
      ∑ n ∈ Finset.range (k+1), lp.single (2 : ℝ≥0∞) n
        ((p875_weight m n : ℂ) * p871_power a b k n) := by
  apply lp.ext
  funext n
  simp only [p875_weightedPower, lp.coeFn_sum, lp.coeFn_single,
    Finset.sum_apply, Finset.sum_pi_single]
  split_ifs with hn
  · rfl
  · have hh : k < n := by
      simp only [Finset.mem_range] at hn
      omega
    rw [p871_power_support a b k n hh, mul_zero]

theorem p875_weightedPower_norm (a b : ℕ → ℝ) (m k : ℕ) :
    ‖p875_weightedPower a b m k‖ ≤ ((k:ℝ)+1)^m * p871_mass (p871_power a b k) k := by
  let f : ℕ → p871_L2 := fun n => lp.single (2 : ℝ≥0∞) n
    ((p875_weight m n : ℂ) * p871_power a b k n)
  have he : p875_weightedPower a b m k = ∑ n ∈ Finset.range (k+1), f n :=
    p875_weightedPower_sum a b m k
  have hn : ‖∑ n ∈ Finset.range (k+1), f n‖ ≤ ∑ n ∈ Finset.range (k+1), ‖f n‖ :=
    norm_sum_le (s := Finset.range (k+1)) f
  have hm : (∑ n ∈ Finset.range (k+1), ‖f n‖) =
      ∑ n ∈ Finset.range (k+1), p875_weight m n * ‖p871_power a b k n‖ := by
    apply Finset.sum_congr rfl
    intro n _
    have hp : 0 < (2 : ℝ≥0∞) := by norm_num
    have hh := lp.norm_single (E := fun _ : ℕ => ℂ) hp n
      ((p875_weight m n : ℂ) * p871_power a b k n)
    have hnon : 0 ≤ p875_weight m n := by unfold p875_weight; positivity
    change ‖f n‖ = _
    change ‖f n‖ = _ at hh
    rw [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
  have hbound : (∑ n ∈ Finset.range (k+1), p875_weight m n * ‖p871_power a b k n‖) ≤
      ((k:ℝ)+1)^m * p871_mass (p871_power a b k) k := by
    unfold p871_mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hmem
    have hn' : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold p875_weight
    gcongr
  rw [he]
  exact hn.trans (hm.le.trans hbound)

#print axioms p875_weightedPower_sum
#print axioms p875_weightedPower_norm

theorem p875_unitary_identification (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (h0 : ∀ x, U 0 x = x)
    (hg : ∀ t : ℝ, 3*C*|t| < 1 →
      ∃ x : (p871_minimal a b).closure.domain, x.val = U t (p871_powerL2 a b 0) ∧
        HasDerivAt (fun r => U r (p871_powerL2 a b 0))
          ((-Complex.I) • (p871_minimal a b).closure x) t)
    (t : ℝ) (ht : 3*C*|t| < 1) :
    p873_series a b (t:ℂ) 0 = U t (p871_powerL2 a b 0) :=
  p874_jacobi_evolution_unique a b C hC ha hb hp _ hg (h0 _) t ht

#print axioms p875_unitary_identification

theorem p875_poly_geometric (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    Summable (fun k : ℕ => ((k:ℝ)+1)^m * q^k) := by
  by_cases hz : q = 0
  · subst q
    apply (summable_nat_add_iff 1).mp
    simpa [pow_succ] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  · have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
    have hs := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one m hn)
    convert hs.mul_left q⁻¹ using 1
    funext k
    push_cast
    rw [pow_succ]
    field_simp
    <;> ring

def p875_weightedTerm (a b : ℕ → ℝ) (m k : ℕ) (z : ℂ) : p871_L2 :=
  (((-Complex.I*z)^k/(k.factorial:ℂ)) • p875_weightedPower a b m k)

theorem p875_weighted_summable (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m : ℕ) :
    Summable (fun k => p875_weightedTerm a b m k z) := by
  have hq : 0 ≤ 3*C*‖z‖ := by positivity
  apply (p875_poly_geometric (3*C*‖z‖) hq hz (m+1)).of_norm_bounded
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

#print axioms p875_poly_geometric
#print axioms p875_weighted_summable

def p875_eval (n : ℕ) : p871_L2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x n
      map_add' := by intros; rfl
      map_smul' := by intros; rfl } 1
    (by intro x; simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x n)

theorem p875_weighted_coordinate (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m n : ℕ) :
    (∑' k, p875_weightedTerm a b m k z) n =
      (p875_weight m n : ℂ) * p873_series a b z 0 n := by
  have hw := (p875_eval n).hasSum (p875_weighted_summable a b C hC ha hb z hz m).hasSum
  have hu := (p875_eval n).hasSum (p871_analytic_series a b C hC ha hb z hz).hasSum
  have he := (hu.mul_left (p875_weight m n : ℂ))
  have heq : (fun k => p875_eval n (p875_weightedTerm a b m k z)) =
      (fun k => (p875_weight m n : ℂ) *
        p875_eval n (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b k)) := by
    funext k
    change ((-Complex.I*z)^k/(k.factorial:ℂ)) *
      ((p875_weight m n : ℂ) * p871_power a b k n) = _
    change _ = (p875_weight m n : ℂ) *
      (((-Complex.I*z)^k/(k.factorial:ℂ)) * p871_power a b k n)
    ring
  rw [heq] at hw
  exact hw.unique he

#print axioms p875_weighted_coordinate

theorem p875_weighted_moments (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (m : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^m * ‖p873_series a b z 0 n‖^2) := by
  let v : p871_L2 := ∑' k, p875_weightedTerm a b m k z
  have hs := (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hs
  intro n
  have hv : v n = (p875_weight m n : ℂ) * p873_series a b z 0 n :=
    p875_weighted_coordinate a b C hC ha hb z hz m n
  rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hw : 0 ≤ p875_weight m n := by unfold p875_weight; positivity
  rw [abs_of_nonneg hw, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh : (n:ℝ)^m ≤ p875_weight m n := by
    unfold p875_weight
    gcongr
    linarith
  have h1 : 1 ≤ p875_weight m n := by
    unfold p875_weight
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+1)
  nlinarith

#print axioms p875_weighted_moments

theorem p875_group_identification (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (h0 : ∀ x, U 0 x = x)
    (hadd : ∀ r s x, U (r+s) x = U r (U s x))
    (hgen : ∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val = x ∧
        y = (-Complex.I) • (p871_minimal a b).closure v)
    (t : ℝ) (ht : 3*C*|t| < 1) :
    p873_series a b (t:ℂ) 0 = U t (p871_powerL2 a b 0) := by
  let e := p871_powerL2 a b 0
  let A := (p871_minimal a b).closure
  have he : e ∈ A.domain :=
    LinearPMap.domain_mono.monotone (p871_minimal a b).le_closure (p871_power_domain a b 0)
  let v : A.domain := ⟨e,he⟩
  have hd : HasDerivAt (fun r : ℝ => U r e) ((-Complex.I) • A v) 0 :=
    (hgen e _).2 ⟨v,rfl,rfl⟩
  apply p875_unitary_identification a b C hC ha hb hp U h0 _ t ht
  intro r hr
  let L : p871_L2 →L[ℝ] p871_L2 := (U r).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hL : HasDerivAt (fun s : ℝ => U r (U s e)) (U r ((-Complex.I) • A v)) 0 := by
    exact L.hasFDerivAt.comp_hasDerivAt 0 hd
  have hfun : (fun s : ℝ => U r (U s e)) = (fun s : ℝ => U s (U r e)) := by
    funext s
    rw [← hadd, ← hadd, add_comm r s]
  rw [hfun] at hL
  obtain ⟨x,hx,hx'⟩ := (hgen _ _).1 hL
  refine ⟨x,hx,?_⟩
  have hshift : HasDerivAt (fun s : ℝ => s-r) 1 r := by
    simpa using (hasDerivAt_id r).sub_const r
  have hL' : HasDerivAt (fun s : ℝ => U s (U r e)) (U r ((-Complex.I) • A v)) (r-r) := by
    simpa using hL
  have hh := hL'.scomp r (h := fun s : ℝ => s-r) hshift
  rw [one_smul] at hh
  have hfun' : (fun s : ℝ => U (s-r) (U r e)) = (fun s : ℝ => U s e) := by
    funext s
    rw [← hadd, sub_add_cancel]
  change HasDerivAt (fun s : ℝ => U (s-r) (U r e)) _ r at hh
  rw [hfun', hx'] at hh
  exact hh

#print axioms p875_group_identification

theorem p875_group_moments (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1))
    (U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (h0 : ∀ x, U 0 x = x)
    (hadd : ∀ r s x, U (r+s) x = U r (U s x))
    (hgen : ∀ x y : p871_L2, HasDerivAt (fun r : ℝ => U r x) y 0 ↔
      ∃ v : (p871_minimal a b).closure.domain, v.val = x ∧
        y = (-Complex.I) • (p871_minimal a b).closure v)
    (t : ℝ) (ht : 3*C*|t| < 1) (m : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^m * ‖U t (p871_powerL2 a b 0) n‖^2) := by
  rw [← p875_group_identification a b C hC ha hb hp U h0 hadd hgen t ht]
  apply p875_weighted_moments a b C hC ha hb
  simpa [Complex.norm_real,Real.norm_eq_abs] using ht

#print axioms p875_group_moments
end
end Lanzarini
