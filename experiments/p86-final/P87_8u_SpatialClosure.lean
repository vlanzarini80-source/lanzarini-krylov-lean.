import P87_8u_SpatialTail

/- Verified in isolated offline replay; repository CI gate still required. -/
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

-- Stronger uniform coordinate estimate on a smaller closed disc.
-- The supporting cutoff bound is the preceding certified local declaration.
theorem p878u_spatial_exponential_bound (a b : ℕ → ℝ)
    (C R S : ℝ) (hC : 0 < C) (hR : 0 ≤ R) (hRS : R < S)
    (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : ‖z‖ ≤ R) (s n : ℕ) :
    ‖p873_series a b z s n‖ ≤
      (R/S)^(n-s) * (∑' k : ℕ, p878u_shiftMajorant C S s k) := by
  let q : ℝ := R/S
  have hS : 0 < S := hR.trans_lt hRS
  have hq0 : 0 ≤ q := div_nonneg hR hS.le
  have hq1 : q < 1 := (div_lt_one hS).2 hRS
  have hCR : 3*C*R < 1 :=
    (mul_lt_mul_of_pos_left hRS (by positivity)).trans hCS
  have hS' : ‖3*C*S‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hCS
  have hmajor : Summable (p878u_shiftMajorant C S s) := by
    convert (summable_choose_mul_geometric_of_norm_lt_one (s+1) hS').mul_left
      ((3*C)^s*((s+1).factorial:ℝ)) using 1
    funext k
    unfold p878u_shiftMajorant
    ring
  let u : ℕ → ℝ := fun k =>
    if n ≤ k+s then p878u_shiftMajorant C R s k else 0
  have hu0 (k : ℕ) : 0 ≤ u k := by
    dsimp [u]
    split_ifs
    · unfold p878u_shiftMajorant
      positivity
    · exact le_rfl
  have hM0 (k : ℕ) : 0 ≤ p878u_shiftMajorant C S s k := by
    unfold p878u_shiftMajorant
    positivity
  have hbnd (k : ℕ) : u k ≤ q^(n-s)*p878u_shiftMajorant C S s k := by
    by_cases hn : n ≤ k+s
    · have hfactor : p878u_shiftMajorant C R s k =
           q^k*p878u_shiftMajorant C S s k := by
        have hR' : R = q*S := by
          dsimp [q]
          field_simp [hS.ne']
        unfold p878u_shiftMajorant
        rw [hR']
        simp only [mul_pow]
        ring
      have hk : n-s ≤ k := by omega
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
      have hpow : q^k ≤ q^(n-s) := by
        calc
          q^k = q^(n-s)*q^d := by rw [← pow_add, ← hd]
          _ ≤ q^(n-s)*1 := mul_le_mul_of_nonneg_left
              (pow_le_one₀ hq0 hq1.le) (by positivity)
          _ = q^(n-s) := mul_one _
      simp only [u,if_pos hn,hfactor]
      exact mul_le_mul_of_nonneg_right hpow (hM0 k)
    · simp only [u,if_neg hn]
      exact mul_nonneg (pow_nonneg hq0 _) (hM0 k)
  have hw : Summable (fun k => q^(n-s)*p878u_shiftMajorant C S s k) :=
    hmajor.mul_left _
  have hu : Summable u := Summable.of_nonneg_of_le hu0 hbnd hw
  calc
    ‖p873_series a b z s n‖ ≤ ∑' k, u k :=
      p878u_spatial_coordinate_bound a b C R hC hR hCR ha hb z hz s n
    _ ≤ ∑' k, q^(n-s)*p878u_shiftMajorant C S s k := hu.tsum_le_tsum hbnd hw
    _ = _ := tsum_mul_left

#print axioms p878u_spatial_exponential_bound
end
end Lanzarini

/- Verified in isolated offline replay; repository CI gate still required. -/
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

-- Summable nonnegative majorant independent of z on a compact complex disc.
theorem p878u_uniform_weighted_majorant (a b : ℕ → ℝ)
    (C R S : ℝ) (hC : 0 < C) (hR : 0 < R) (hRS : R < S)
    (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (s p : ℕ) :
    ∃ w : ℕ → ℝ, Summable w ∧ (∀ n, 0 ≤ w n) ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ∀ n : ℕ,
        (n:ℝ)^p * ‖p873_series a b z s n‖^2 ≤ w n := by
  let q : ℝ := R/S
  let B : ℝ := ∑' k : ℕ, p878u_shiftMajorant C S s k
  let D : ℝ := B/q^s
  have hS : 0 < S := hR.trans hRS
  have hq0 : 0 < q := div_pos hR hS
  have hq1 : q < 1 := (div_lt_one hS).2 hRS
  have hB : 0 ≤ B := tsum_nonneg (fun k => by
    unfold p878u_shiftMajorant
    positivity)
  have hD : 0 ≤ D := div_nonneg hB (pow_nonneg hq0.le _)
  let w : ℕ → ℝ := fun n => D^2*((n:ℝ)^p*(q^2)^n)
  have hq2 : ‖q^2‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    nlinarith
  have hw : Summable w :=
    (summable_pow_mul_geometric_of_norm_lt_one p hq2).mul_left (D^2)
  refine ⟨w,hw,fun n => by dsimp [w]; positivity,?_⟩
  intro z hz n
  have hz0 : ‖p873_series a b z s n‖ ≤ q^(n-s)*B :=
    p878u_spatial_exponential_bound a b C R S hC hR.le hRS hCS ha hb z hz s n
  have hpow : q^(n-s)*q^s ≤ q^n := by
    have hn : n ≤ n-s+s := by omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hn
    calc
      q^(n-s)*q^s = q^(n-s+s) := (pow_add _ _ _).symm
      _ = q^n*q^d := by rw [hd,pow_add]
      _ ≤ q^n*1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ hq0.le hq1.le) (by positivity)
      _ = q^n := mul_one _
  have hlin : q^(n-s)*B ≤ D*q^n := by
    have hh : q^(n-s)*B ≤ (B*q^n)/q^s := by
      apply (le_div_iff₀ (pow_pos hq0 _)).2
      calc
        q^(n-s)*B*q^s = B*(q^(n-s)*q^s) := by ring
        _ ≤ B*q^n := mul_le_mul_of_nonneg_left hpow hB
    convert hh using 1
    dsimp [D]
    ring
  have hnorm := hz0.trans hlin
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    (n:ℝ)^p * ‖p873_series a b z s n‖^2 ≤ (n:ℝ)^p*(D*q^n)^2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = w n := by
      unfold w
      rw [mul_pow,← pow_mul,Nat.mul_comm n 2,pow_mul]
      ring

#print axioms p878u_uniform_weighted_majorant
end
end Lanzarini

/- Verified in isolated offline replay; repository CI gate still required. -/
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

theorem p878u_uniform_weighted_series (a b : ℕ → ℝ)
    (C R S : ℝ) (hC : 0 < C) (hR : 0 < R) (hRS : R < S)
    (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (s p : ℕ) :
    TendstoUniformlyOn
      (fun N (z : ℂ) => ∑ n ∈ Finset.range N, (n:ℝ)^p * ‖p873_series a b z s n‖^2)
      (fun z : ℂ => ∑' n : ℕ, (n:ℝ)^p * ‖p873_series a b z s n‖^2)
      atTop (Metric.closedBall (0:ℂ) R) := by
  obtain ⟨w,hw,hw0,hbound⟩ :=
    p878u_uniform_weighted_majorant a b C R S hC hR hRS hCS ha hb s p
  apply tendstoUniformlyOn_tsum_nat hw
  intro n z hz
  have hzR : ‖z‖ ≤ R := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hz
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact hbound z hzR n

#print axioms p878u_uniform_weighted_series
end
end Lanzarini

/- Verified in isolated offline replay; repository CI gate still required. -/
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

-- Squared l2 tail, i.e. the squared norm of the coordinate tail.
-- The geometric factor is finite by the strict radius ratio.
theorem p878u_squared_spatial_tail (a b : ℕ → ℝ)
    (C R S : ℝ) (hC : 0 < C) (hR : 0 < R) (hRS : R < S)
    (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : ‖z‖ ≤ R) (s N : ℕ) (hN : s ≤ N) :
    (∑' k : ℕ, ‖p873_series a b z s (N+k)‖^2) ≤
      ((R/S)^(N-s)*(∑' k : ℕ, p878u_shiftMajorant C S s k))^2 *
        (∑' k : ℕ, ((R/S)^2)^k) := by
  let q : ℝ := R/S
  let B : ℝ := ∑' k : ℕ, p878u_shiftMajorant C S s k
  let A : ℝ := (q^(N-s)*B)^2
  have hS : 0 < S := hR.trans hRS
  have hq0 : 0 < q := div_pos hR hS
  have hq1 : q < 1 := (div_lt_one hS).2 hRS
  have hq2 : ‖q^2‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    nlinarith
  have hgeometric : Summable (fun k : ℕ => (q^2)^k) :=
    summable_geometric_of_norm_lt_one hq2
  have hw : Summable (fun k : ℕ => A*(q^2)^k) :=
    hgeometric.mul_left A
  have hbnd (k : ℕ) : ‖p873_series a b z s (N+k)‖^2 ≤ A*(q^2)^k := by
    have hh : ‖p873_series a b z s (N+k)‖ ≤ q^(N+k-s)*B :=
      p878u_spatial_exponential_bound a b C R S hC hR.le hRS hCS ha hb z hz s (N+k)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    have hindex : N+k-s = N-s+k := by omega
    calc
      _ ≤ (q^(N+k-s)*B)^2 := hsq
      _ = A*(q^2)^k := by
        dsimp [A]
        rw [hindex,pow_add]
        simp only [mul_pow]
        have hpow : (q^k)^2 = (q^2)^k := by
          rw [← pow_mul, Nat.mul_comm k 2,pow_mul]
        rw [hpow]
        ring
  have hu : Summable (fun k : ℕ => ‖p873_series a b z s (N+k)‖^2) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hbnd hw
  calc
    _ ≤ ∑' k, A*(q^2)^k := hu.tsum_le_tsum hbnd hw
    _ = _ := tsum_mul_left

#print axioms p878u_squared_spatial_tail
end
end Lanzarini

open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

-- Coordinate projection onto the sites N,N+1,... in l2.
def p878u_tailProj (N : ℕ) (x : p871_L2) : p871_L2 :=
  ⟨fun n => if N ≤ n then x n else 0, by
    have hx := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hx ⊢
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ hx
    intro n
    by_cases hn : N ≤ n
    · simp [hn]
    · simp only [hn,if_false,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
      positivity⟩

theorem p878u_tailProj_idempotent (N : ℕ) (x : p871_L2) :
    p878u_tailProj N (p878u_tailProj N x) = p878u_tailProj N x := by
  apply lp.ext
  funext n
  change (if N ≤ n then (if N ≤ n then x n else 0) else 0) =
    (if N ≤ n then x n else 0)
  by_cases h : N ≤ n <;> simp [h]

theorem p878u_tailProj_norm_sq (N : ℕ) (x : p871_L2) :
    ‖p878u_tailProj N x‖^2 = ∑' k : ℕ, ‖x (N+k)‖^2 := by
  let y := p878u_tailProj N x
  have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
  have hs := (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hn hs
  have hpref : (∑ k ∈ Finset.range N, ‖y k‖^2) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k < N := Finset.mem_range.mp hk
    change ‖(if N ≤ k then x k else 0)‖^2 = 0
    simp [show ¬N ≤ k by omega]
  have htail : (fun k : ℕ => ‖y (k+N)‖^2) =
      fun k : ℕ => ‖x (N+k)‖^2 := by
    funext k
    change ‖(if N ≤ k+N then x (k+N) else 0)‖^2 = _
    simp [show N ≤ k+N by omega,add_comm k N]
  have hh := hs.sum_add_tsum_nat_add N
  rw [hpref,zero_add,htail] at hh
  exact hn.trans hh.symm

theorem p878u_tailProj_quantitative (a b : ℕ → ℝ)
    (C R S : ℝ) (hC : 0 < C) (hR : 0 < R) (hRS : R < S)
    (hCS : 3*C*S < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : ‖z‖ ≤ R) (s N : ℕ) (hN : s ≤ N) :
    ‖p878u_tailProj N (p873_series a b z s)‖^2 ≤
      ((R/S)^(N-s)*(∑' k : ℕ, p878u_shiftMajorant C S s k))^2 *
        (∑' k : ℕ, ((R/S)^2)^k) := by
  rw [p878u_tailProj_norm_sq]
  exact p878u_squared_spatial_tail a b C R S hC hR hRS hCS ha hb z hz s N hN

#print axioms p878u_tailProj_idempotent
#print axioms p878u_tailProj_norm_sq
#print axioms p878u_tailProj_quantitative
end
end Lanzarini

open scoped ENNReal InnerProductSpace BigOperators
namespace Lanzarini
noncomputable section

theorem p878u_tailProj_orthogonal (N : ℕ) (x : p871_L2) :
    inner ℂ (p878u_tailProj N x) (x-p878u_tailProj N x) = 0 := by
  rw [lp.inner_eq_tsum]
  have hz (n : ℕ) : inner ℂ ((p878u_tailProj N x) n)
      ((x - p878u_tailProj N x) n) = 0 := by
    change inner ℂ (if N ≤ n then x n else 0)
      (x n - (if N ≤ n then x n else 0)) = 0
    by_cases hn : N ≤ n <;> simp [hn]
  simp only [hz, tsum_zero]

theorem p878u_tailProj_contractive (N : ℕ) (x : p871_L2) :
    ‖p878u_tailProj N x‖ ≤ ‖x‖ := by
  let y := p878u_tailProj N x
  have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  have hy := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
  have hs := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have ht := (lp.memℓp y).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hn hy hs ht
  have hb (n : ℕ) : ‖y n‖^2 ≤ ‖x n‖^2 := by
    change ‖(if N ≤ n then x n else 0)‖^2 ≤ ‖x n‖^2
    by_cases h : N ≤ n
    · simp [h]
    · simp [h]
  have h2 : ‖y‖^2 ≤ ‖x‖^2 := by
    rw [hy,hn]
    exact ht.tsum_le_tsum hb hs
  change ‖y‖ ≤ ‖x‖
  nlinarith [norm_nonneg y,norm_nonneg x]

#print axioms p878u_tailProj_orthogonal
#print axioms p878u_tailProj_contractive
end
end Lanzarini
