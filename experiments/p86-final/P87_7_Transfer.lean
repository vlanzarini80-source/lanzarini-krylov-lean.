import P87_7_PhysicalTaylor
open Filter Asymptotics
open scoped BigOperators ENNReal Topology
namespace Lanzarini
noncomputable section

def p877_cut_b (M : ℕ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < M then b n else 0

theorem p877_trunc_zero_above (M : ℕ) (a b : ℕ → ℝ) (k n : ℕ) (h : M ≤ n) :
    p871_truncated M a b k n = 0 := by
  cases k <;> simp [p871_truncated, p871_cut, not_lt.mpr h]

theorem p877_cut_power_eq (M : ℕ) (hM : 0 < M) (a b : ℕ → ℝ) (k : ℕ) :
    p871_power a (p877_cut_b M b) k = p871_truncated M a b k := by
  induction k with
  | zero =>
    funext n
    by_cases hn : n < M
    · simp [p871_truncated, p871_cut, hn, p871_power]
    · have hne : n ≠ 0 := by omega
      simp [p871_truncated, p871_cut, hn, p871_power, hne]
  | succ k ih =>
    funext n
    change p871_step a (p877_cut_b M b) (p871_power a (p877_cut_b M b) k) n =
      p871_cut M (p871_step a b (p871_truncated M a b k)) n
    rw [ih]
    by_cases hn : n < M
    · by_cases hn1 : n+1 < M
      · simp [p871_step,p871_cut,p877_cut_b,hn,hn1]
      · have hz := p877_trunc_zero_above M a b k (n+1) (by omega)
        simp [p871_step,p871_cut,p877_cut_b,hn,hn1,hz]
    · have hz := p877_trunc_zero_above M a b k n (by omega)
      have hn1 : ¬ n+1 < M := by omega
      simp [p871_step,p871_cut,p877_cut_b,hn,hn1,hz]

theorem p877_cut_growth (M : ℕ) (b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    ∀ n : ℕ, |p877_cut_b M b n| ≤ C*((n:ℝ)+1) := by
  intro n
  by_cases hn : n < M
  · simpa [p877_cut_b,hn] using hb n
  · simp [p877_cut_b,hn]
    positivity

theorem p877_cut_coeff_locality (M : ℕ) (hM : 0 < M) (a b : ℕ → ℝ) (j d : ℕ)
    (hd : d < 2*M) :
    p876_coeff (p871_power a (p877_cut_b M b)) j d =
      p876_coeff (p871_power a b) j d := by
  have he : p871_power a (p877_cut_b M b) = p871_truncated M a b :=
    funext (p877_cut_power_eq M hM a b)
  rw [he]
  exact p876_coeff_locality M a b j d hd

#print axioms p877_trunc_zero_above
#print axioms p877_cut_power_eq
#print axioms p877_cut_growth
#print axioms p877_cut_coeff_locality

theorem p877_cut_series_support (M : ℕ) (hM : 0 < M) (a b : ℕ → ℝ)
    (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (n : ℕ) (hn : M ≤ n) :
    p873_series a (p877_cut_b M b) z 0 n = 0 := by
  have hs := p875_weighted_coordinate a (p877_cut_b M b) C hC ha
    (p877_cut_growth M b C hC hb) z hz 0 n
  have hw := (p875_eval n).hasSum
    (p875_weighted_summable a (p877_cut_b M b) C hC ha
      (p877_cut_growth M b C hC hb) z hz 0).hasSum
  have he : (fun k => p875_eval n (p875_weightedTerm a (p877_cut_b M b) 0 k z)) =
      (fun _ : ℕ => (0:ℂ)) := by
    funext k
    change ((-Complex.I*z)^k/(k.factorial:ℂ)) *
      ((p875_weight 0 n : ℂ) * p871_power a (p877_cut_b M b) k n) = 0
    rw [p877_cut_power_eq M hM a b k, p877_trunc_zero_above M a b k n hn, mul_zero, mul_zero]
  rw [he] at hw
  have hzero := hw.unique (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0)
  change (∑' k, p875_weightedTerm a (p877_cut_b M b) 0 k z) n = 0 at hzero
  rw [hs] at hzero
  simpa [p875_weight] using hzero

def p877_moment (a b : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n:ℝ)^j * ‖p873_series a b (t:ℂ) 0 n‖^2

theorem p877_cut_moment_finite (M : ℕ) (hM : 0 < M) (a b : ℕ → ℝ)
    (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) (j : ℕ) :
    p877_moment a (p877_cut_b M b) j t =
      ∑ n ∈ Finset.range M, (n:ℝ)^j * ‖p873_series a (p877_cut_b M b) (t:ℂ) 0 n‖^2 := by
  unfold p877_moment
  apply tsum_eq_sum
  intro n hn
  have hn' : M ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
  rw [p877_cut_series_support M hM a b C hC ha hb (t:ℂ) ht n hn']
  simp

theorem p877_moment_transfer (M : ℕ) (hM : 0 < M) (a b : ℕ → ℝ)
    (C R : ℝ) (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : |t| ≤ R) (j : ℕ) :
    |p877_moment a b j t - p877_moment a (p877_cut_b M b) j t| ≤
      (|t|/R)^(2*M) *
        ((∑' k : ℕ, ‖p876_coeff (p871_power a b) j (k+2*M) * (R:ℂ)^(k+2*M)‖) +
         (∑' k : ℕ, ‖p876_coeff (p871_power a (p877_cut_b M b)) j (k+2*M) * (R:ℂ)^(k+2*M)‖)) := by
  let L : ℕ := 2*M
  let P : ℂ := ∑ k ∈ Finset.range L, p876_coeff (p871_power a b) j k * (t:ℂ)^k
  have hp : (∑ k ∈ Finset.range L, p876_coeff (p871_power a (p877_cut_b M b)) j k * (t:ℂ)^k) = P := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [p877_cut_coeff_locality M hM a b j k (Finset.mem_range.mp hk)]
  have hi := p877_physical_remainder a b C R hC hR hCR ha hb t ht j L
  have hf := p877_physical_remainder a (p877_cut_b M b) C R hC hR hCR ha
    (p877_cut_growth M b C hC hb) t ht j L
  rw [hp] at hf
  let x : ℂ := (p877_moment a b j t : ℂ)
  let y : ℂ := (p877_moment a (p877_cut_b M b) j t : ℂ)
  have he : |p877_moment a b j t - p877_moment a (p877_cut_b M b) j t| = ‖x-y‖ := by
    rw [← Real.norm_eq_abs]
    dsimp [x,y]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [he]
  have hxy : x-y = (x-P)-(y-P) := by ring
  rw [hxy]
  calc
    ‖(x-P)-(y-P)‖ ≤ ‖x-P‖+‖y-P‖ := norm_sub_le _ _
    _ ≤ _ := by
      change ‖x-P‖+‖y-P‖ ≤ _
      exact (add_le_add hi hf).trans_eq (by ring)

#print axioms p877_cut_series_support
#print axioms p877_cut_moment_finite
#print axioms p877_moment_transfer

end
end Lanzarini
