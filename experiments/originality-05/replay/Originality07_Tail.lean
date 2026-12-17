import Originality05C_Rows
import Originality05C_Tail
namespace Lanzarini.Originality07
open Finset Filter
open Originality05C
open scoped Topology
noncomputable section

def rowSum (T : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, rowTerm T (n+1) (i+1)

theorem row_small (T η : ℝ) (hT : 1 ≤ T) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, rowSum T n ≤ η := by
  let r := min (1/2:ℝ) (η/4)
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1/2 := min_le_left _ _
  have hrη : r ≤ η/4 := min_le_right _ _
  obtain ⟨N0,hN0⟩ := exists_nat_ge (48*T/r+16*T+2)
  have htend : Tendsto (fun p : ℕ => 48*T*((p:ℝ)^3*(1/2:ℝ)^p)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul (48*T)
  obtain ⟨N1,hN1⟩ := eventually_atTop.mp (htend.eventually_le_const (by positivity : 0<η/2))
  refine ⟨max N0 N1, ?_⟩
  intro n hn
  let p := n+1
  have hp0 : N0 ≤ p := by dsimp [p]; omega
  have hp1 : N1 ≤ p := by dsimp [p]; omega
  have hpR : 48*T/r+16*T+2 ≤ (p:ℝ) := hN0.trans (by exact_mod_cast hp0)
  have hdiv0 : 0 ≤ 48*T/r := by positivity
  have hp2 : 2 ≤ p := by
    by_contra! h
    have hh : (p:ℝ) < 2 := by exact_mod_cast h
    linarith
  have hbase : 48*T/(p:ℝ) ≤ r := by
    apply (div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr
    have hh : 48*T/r ≤ (p:ℝ) := by linarith
    have := (div_le_iff₀ hr0).mp hh
    linarith
  let F : ℝ := 48*T*(p:ℝ)^2*(1/2:ℝ)^p
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hgeom : (∑ i ∈ range n, r^(i+1)) ≤ 2*r := by
    simp_rw [pow_succ]
    rw [← sum_mul, geom_sum_eq (by linarith : r ≠ 1)]
    have he : (r^n-1)/(r-1) = (1-r^n)/(1-r) := by
      field_simp [show r-1 ≠ 0 by linarith, show 1-r ≠ 0 by linarith]
      <;> ring
    rw [he]
    have hsum : (1-r^n)/(1-r) ≤ 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1-r)).mpr
      linarith [pow_nonneg hr0.le n]
    exact mul_le_mul_of_nonneg_right hsum hr0.le
  have hfar : (p:ℝ)*F ≤ η/2 := by
    have h := hN1 p hp1
    dsimp [F]
    convert h using 1 <;> ring
  unfold rowSum
  change (∑ i ∈ range n, rowTerm T p (i+1)) ≤ η
  calc
    _ ≤ ∑ i ∈ range n, (r^(i+1)+F) := by
      apply sum_le_sum
      intro i hi
      have hk : i+1 < p := by have := mem_range.mp hi; dsimp [p]; omega
      by_cases hh : 2*(i+1) ≤ p
      · exact ((rowTerm_near T (by linarith) p (i+1) (by omega) hk hh).trans
           (pow_le_pow_left₀ (by positivity) hbase _)).trans (le_add_of_nonneg_right hF)
      · exact (rowTerm_far T hT p (i+1) hp2 (by linarith) hk (by omega)).trans
          (le_add_of_nonneg_left (pow_nonneg hr0.le _))
    _ = (∑ i ∈ range n, r^(i+1)) + (n:ℝ)*F := by rw [sum_add_distrib]; simp
    _ ≤ 2*r + (p:ℝ)*F := by
      apply add_le_add hgeom
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ p by dsimp [p]; omega)) hF
    _ ≤ η := by linarith

theorem triangle_step (B : ℕ→ℝ) (D : ℝ) (x y : ℕ→ℝ) (L : ℕ→ℕ→ℝ)
    (hrow : ∀ n, ∑ j ∈ range n, |L n j| ≤ B n)
    (heq : ∀ n, x n + ∑ j ∈ range n, L n j*x j = y n)
    (n : ℕ) (H Y : ℝ) (hH : 0≤H)
    (hy : |y n| ≤ Y*D) (hx : ∀ j<n, |x j|≤H) :
    |x n| ≤ Y*D+B n*H := by
  have he : x n = y n - ∑ j ∈ range n, L n j*x j := by linarith [heq n]
  rw [he]
  calc
    _ ≤ |y n| + |∑ j ∈ range n,L n j*x j| := abs_sub _ _
    _ ≤ Y*D + ∑ j ∈ range n, |L n j*x j| :=
      add_le_add hy (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ Y*D + ∑ j ∈ range n, |L n j| * H := by
      gcongr with j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx j (mem_range.mp hj)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (hrow n) hH) _

-- The finite head has its own radius-independent forcing bound Y0.
theorem triangle_sharp (B : ℕ→ℝ) (N : ℕ) (η Y0 Y : ℝ)
    (hB : ∀ n, 0≤B n) (hη : 0≤η) (hη1 : η<1)
    (hY0 : 0≤Y0) (hY : 0≤Y) (htail : ∀ n≥N, B n≤η)
    (D : ℝ) (x y : ℕ→ℝ) (L : ℕ→ℕ→ℝ)
    (hD : 0≤D) (hy0 : ∀ n<N, |y n|≤Y0*D) (hy : ∀ n, |y n|≤Y*D)
    (hrow : ∀ n, ∑ j ∈ range n, |L n j| ≤ B n)
    (heq : ∀ n, x n + ∑ j ∈ range n, L n j*x j = y n) :
    ∀ n, |x n| ≤ max (headBound B Y0 N) (Y/(1-η))*D := by
  let H := headBound B Y0
  have hlo : ∀ n, 2*Y0 ≤ H n := headBound_lower B Y0 hY0 hB
  have hm : Monotone H := headBound_monotone B Y0 hY0 hB
  have hn : ∀ n, 0≤H n := fun n => by linarith [hlo n]
  have hhead : ∀ n<N, |x n|≤H (n+1)*D := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hN
      have hs := triangle_step B D x y L hrow heq n (H n*D) Y0
        (mul_nonneg (hn n) hD) (hy0 n hN) (fun j hj =>
          (ih j hj (by omega)).trans (mul_le_mul_of_nonneg_right (hm (by omega)) hD))
      have hh : H (n+1)=(1+B n)*H n := rfl
      rw [hh]
      have hYH : Y0≤H n := by linarith [hlo n]
      nlinarith [mul_le_mul_of_nonneg_right hYH hD]
  let C := max (H N) (Y/(1-η))
  have hC : 0≤C := (hn N).trans (le_max_left _ _)
  have hCY : Y≤(1-η)*C := by
    have h := (div_le_iff₀ (by linarith : 0<1-η)).mp (le_max_right (H N) (Y/(1-η)))
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    change |x n|≤C*D
    by_cases hN : n<N
    · exact (hhead n hN).trans (mul_le_mul_of_nonneg_right ((hm (by omega)).trans (le_max_left _ _)) hD)
    · have h := triangle_step B D x y L hrow heq n (C*D) Y (mul_nonneg hC hD)
          (hy n) (fun j hj => ih j hj)
      have h1 := mul_le_mul_of_nonneg_right (htail n (by omega)) (mul_nonneg hC hD)
      have h2 := mul_le_mul_of_nonneg_right hCY hD
      nlinarith

#print axioms row_small
#print axioms triangle_step
#print axioms triangle_sharp
end
end Lanzarini.Originality07
