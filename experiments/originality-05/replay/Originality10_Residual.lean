import Originality09_Necessary
namespace Lanzarini.Originality10
open Finset Originality05C Originality05D Originality06 Originality07 Originality09
noncomputable section
set_option maxHeartbeats 1300000 in
theorem physical_uniform_residual (A β e : ℝ) (hβ : 0 < β) (hA : β ≤ A) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, 1 < β*R → β*R-1 ≤ δ →
      ∀ b d : ℕ → ℝ, p878zl_admissible A β p878zk_flat b →
      p878zl_admissible A β p878zk_flat d → 0 < originality02_KDist R b d → ∀ n : ℕ,
      |(β*R-1)^2*(|weightedX b d n|-|weightedY b d n|)| ≤ e*originality02_KDist R b d := by
  have hA0 : 0 < A := hβ.trans_le hA
  obtain ⟨M,hM,hMbound⟩ := physical_factorial_explicit_upper A β hβ hA
  let C := 14*A*M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let η := e/(C+1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηC : η*C ≤ e := by
    have hh : η*(C+1)=e := by dsimp [η]; field_simp
    linarith
  let T := (A/β)^2
  have hT : 1 ≤ T := by
    have hh : 1 ≤ A/β := (le_div_iff₀ hβ).mpr (by simpa using hA)
    dsimp [T]
    nlinarith
  obtain ⟨N,hN⟩ := row_small T η hT hη
  let B := rowSum T
  have hB : ∀ n, 0 ≤ B n := by
    intro n
    dsimp [B,rowSum,rowTerm]
    exact sum_nonneg (fun _ _ => by positivity)
  let Y0 := β^2*((N:ℝ)+1)*(2*(N:ℝ)+1)
  let H := headBound B Y0 N
  have hY0 : 0 ≤ Y0 := by dsimp [Y0]; positivity
  have hH : 0 ≤ H := by
    have hh := headBound_lower B Y0 hY0 hB N
    dsimp [H]
    linarith
  let δ := min 1 (e/(2*H+1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro R hR huδ b d hb hd hD n
  let u := β*R-1
  let z := β*R
  let D := originality02_KDist R b d
  have hu : 0 < u := by dsimp [u]; linarith
  have hz : 1 < z := hR
  change u ≤ δ at huδ
  have hu1 : u ≤ 1 := huδ.trans (min_le_left _ _)
  have huH : u*(2*H+1) ≤ e := (le_div_iff₀ (by positivity : 0<2*H+1)).mp (huδ.trans (min_le_right _ _))
  have hu2 : u^2 ≤ 1 := by nlinarith [mul_nonneg hu.le (show 0≤1-u by linarith)]
  have huH' : u^2*(2*H) ≤ e := by
    have hh : u^2 ≤ u := by nlinarith [mul_nonneg hu.le (show 0≤1-u by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hh hH]
  let x := z^2-1
  have hxu : u ≤ x := by dsimp [x,z,u]; nlinarith
  have hx : 0 < x := hu.trans_le hxu
  have hquot : u^2/x^2 ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_left₀ hu.le hxu 2)
  have hMscale : u^2*(M*(1+6/x^2)) ≤ 7*M := by
    have hh : u^2*(1+6/x^2)=u^2+6*(u^2/x^2) := by ring
    calc
      _ = M*(u^2+6*(u^2/x^2)) := by rw [←hh]; ring
      _ ≤ M*7 := mul_le_mul_of_nonneg_left (by linarith only [hu2,hquot]) hM
      _ = 7*M := by ring
  have hglobal (j : ℕ) : u^2*|weightedX b d j| ≤ C*D := by
    have hsum : 0 ≤ b (j+1)+d (j+1) := by linarith [(hb.2.2 (j+1)).1,(hd.2.2 (j+1)).1]
    have hsumA : b (j+1)+d (j+1) ≤ 2*A := by linarith [(hb.2.2 (j+1)).2,(hd.2.2 (j+1)).2]
    have hW := hMbound R hR b d hb hd j
    change factWeight j*|b (j+1)-d (j+1)| ≤ (M*(1+6/x^2))*D at hW
    have hh : u^2*(factWeight j*|b (j+1)-d (j+1)|) ≤ 7*M*D := calc
      _ ≤ u^2*((M*(1+6/x^2))*D) := mul_le_mul_of_nonneg_left hW (sq_nonneg u)
      _ = (u^2*(M*(1+6/x^2)))*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hMscale hD.le
    rw [weightedX_abs_eq b d j hsum]
    calc
      _ = (u^2*(factWeight j*|b (j+1)-d (j+1)|))*(b (j+1)+d (j+1)) := by ring
      _ ≤ (7*M*D)*(2*A) := mul_le_mul hh hsumA hsum (by positivity)
      _ = _ := by dsimp [C]; ring
  have hy (j : ℕ) : |weightedY b d j| ≤ gain β R j*D := by
    convert weightedY_bound A β R hβ hR b d hb hd j using 1 <;> unfold gain <;> push_cast <;> ring
  have hrow (j : ℕ) : ∑ i ∈ range j, |weightedL b d j i| ≤ B j :=
    weighted_row_bound T (weightedL b d) j (weightedL_bound A β hβ b d hb hd j)
  have hsec := normalized_secant A β hβ b d hb hd
  have hdiff : abs (|weightedX b d n| - |weightedY b d n|) ≤
      |weightedX b d n-weightedY b d n| := abs_abs_sub_abs_le_abs_sub _ _
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  change u^2*abs (|weightedX b d n| - |weightedY b d n|) ≤ e*D
  by_cases hn : n<N
  · have hhead := finite_head_control B D Y0 N (weightedX b d) (weightedY b d) (weightedL b d)
        hB hD.le hY0
        (fun j hj => (hy j).trans (mul_le_mul_of_nonneg_right (gain_head β R hR N j hj) hD.le))
        hrow hsec n hn
    change |weightedX b d n| ≤ H*D at hhead
    have hYH : Y0 ≤ H := by
      have hh := headBound_lower B Y0 hY0 hB N
      dsimp [H]
      linarith
    have hyh := ((hy n).trans (mul_le_mul_of_nonneg_right (gain_head β R hR N n hn) hD.le)).trans
      (mul_le_mul_of_nonneg_right hYH hD.le)
    have hsmall : abs (|weightedX b d n| - |weightedY b d n|) ≤ 2*H*D :=
      (abs_sub _ _).trans (by rw [abs_abs,abs_abs]; linarith)
    calc
      _ ≤ u^2*(2*H*D) := mul_le_mul_of_nonneg_left hsmall (sq_nonneg u)
      _ = (u^2*(2*H))*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right huH' hD.le
  · have hprev (j : ℕ) (hj : j<n) : |weightedX b d j| ≤ C*D/u^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      convert hglobal j using 1 <;> ring
    have hBn : B n ≤ η := hN n (by omega)
    have heq : weightedX b d n-weightedY b d n = -(∑ j ∈ range n, weightedL b d n j*weightedX b d j) := by
      linarith [hsec n]
    have hsum : |weightedX b d n-weightedY b d n| ≤ B n*(C*D/u^2) := by
      rw [heq,abs_neg]
      calc
        _ ≤ ∑ j ∈ range n, |weightedL b d n j*weightedX b d j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range n, |weightedL b d n j| *(C*D/u^2) := by
          apply sum_le_sum
          intro j hj
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hprev j (mem_range.mp hj)) (abs_nonneg _)
        _ ≤ _ := by
          rw [←sum_mul]
          exact mul_le_mul_of_nonneg_right (hrow n) (by positivity)
    calc
      _ ≤ u^2*(B n*(C*D/u^2)) := mul_le_mul_of_nonneg_left (hdiff.trans hsum) (sq_nonneg u)
      _ = B n*C*D := by field_simp [hu.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hBn hC).trans hηC) hD.le

#print axioms physical_uniform_residual
end
end Lanzarini.Originality10
