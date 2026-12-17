import Originality08_Uniform
import Originality09_Scalar
namespace Lanzarini.Originality09
open Finset Originality05C Originality05D Originality06 Originality07
noncomputable section

def coordRatio (β R : ℝ) (b d : ℕ → ℝ) (n : ℕ) : ℝ :=
  (β*R-1)^2 * (factWeight n*|b (n+1)-d (n+1)| / originality02_KDist R b d)

theorem weightedX_abs_eq (b d : ℕ → ℝ) (n : ℕ)
    (h : 0 ≤ b (n+1)+d (n+1)) :
    |weightedX b d n| = factWeight n*|b (n+1)-d (n+1)| *(b (n+1)+d (n+1)) := by
  unfold weightedX sqGap
  rw [show b (n+1)^2-d (n+1)^2=(b (n+1)-d (n+1))*(b (n+1)+d (n+1)) by ring,
      abs_mul,abs_mul,abs_of_nonneg (factWeight_pos n).le,abs_of_nonneg h]
  ring

theorem finite_head_control (B : ℕ → ℝ) (D Y0 : ℝ) (N : ℕ)
    (x y : ℕ → ℝ) (L : ℕ → ℕ → ℝ)
    (hB : ∀ n, 0 ≤ B n) (hD : 0 ≤ D) (hY0 : 0 ≤ Y0)
    (hy : ∀ n < N, |y n| ≤ Y0*D)
    (hrow : ∀ n, ∑ j ∈ range n, |L n j| ≤ B n)
    (heq : ∀ n, x n+∑ j ∈ range n, L n j*x j=y n)
    (n : ℕ) (hn : n < N) : |x n| ≤ headBound B Y0 N*D := by
  let H := headBound B Y0
  have hlo : ∀ j, 2*Y0 ≤ H j := headBound_lower B Y0 hY0 hB
  have hm : Monotone H := headBound_monotone B Y0 hY0 hB
  have hnon : ∀ j, 0≤H j := fun j => by linarith [hlo j]
  have hhead : ∀ j<N, |x j|≤H (j+1)*D := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hs := triangle_step B D x y L hrow heq j (H j*D) Y0
        (mul_nonneg (hnon j) hD) (hy j hj) (fun i hi =>
          (ih i hi (by omega)).trans (mul_le_mul_of_nonneg_right (hm (by omega)) hD))
      have hh : H (j+1)=(1+B j)*H j := rfl
      rw [hh]
      have hYH : Y0≤H j := by linarith [hlo j]
      nlinarith [mul_le_mul_of_nonneg_right hYH hD]
  exact (hhead n hn).trans (mul_le_mul_of_nonneg_right (hm (by omega)) hD)

-- Asymptotic profile bound holds for every coordinate of every admissible pair.
-- The error is uniform in the pair, depth and the observation radius.
set_option maxHeartbeats 1300000 in
theorem physical_profile_envelope (A β e : ℝ) (hβ : 0 < β) (hA : β ≤ A) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, 1 < β*R → β*R-1 ≤ δ →
      ∀ b d : ℕ → ℝ, p878zl_admissible A β p878zk_flat b →
      p878zl_admissible A β p878zk_flat d → 0 < originality02_KDist R b d → ∀ n : ℕ,
      coordRatio β R b d n*(b (n+1)+d (n+1)) ≤
        (2*β^2*(β*R)^2/Real.exp 2)*shape (((n:ℝ)+1)*(β*R-1)/(β*R))+e := by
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
  let δ := min 1 (e/(H+1))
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
  have huH : u*(H+1) ≤ e := (le_div_iff₀ (by positivity : 0<H+1)).mp (huδ.trans (min_le_right _ _))
  have hu2 : u^2 ≤ 1 := by nlinarith [mul_nonneg hu.le (show 0≤1-u by linarith)]
  have huH' : u^2*H ≤ e := by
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
  have hs : 0 ≤ shape (((n:ℝ)+1)*u/z) := (shape_deficit _ (by positivity)).2.1
  have hg := gain_profile_upper β R hR n
  rw [scalarGain_eq] at hg
  change u^2*gain β R n ≤ (2*β^2*z^2/Real.exp 2)*shape (((n:ℝ)+1)*u/z) at hg
  have hfin : u^2*|weightedX b d n| ≤ ((2*β^2*z^2/Real.exp 2)*shape (((n:ℝ)+1)*u/z)+e)*D := by
    by_cases hn : n<N
    · have hhead := finite_head_control B D Y0 N (weightedX b d) (weightedY b d) (weightedL b d)
        hB hD.le hY0
        (fun j hj => (hy j).trans (mul_le_mul_of_nonneg_right (gain_head β R hR N j hj) hD.le))
        hrow hsec n hn
      change |weightedX b d n| ≤ H*D at hhead
      calc
        _ ≤ u^2*(H*D) := mul_le_mul_of_nonneg_left hhead (sq_nonneg u)
        _ = (u^2*H)*D := by ring
        _ ≤ e*D := mul_le_mul_of_nonneg_right huH' hD.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hD.le
    · have hprev (j : ℕ) (hj : j<n) : |weightedX b d j| ≤ C*D/u^2 := by
        apply (le_div_iff₀ (by positivity)).mpr
        convert hglobal j using 1 <;> ring
      have hh := triangle_step B D (weightedX b d) (weightedY b d) (weightedL b d)
        hrow hsec n (C*D/u^2) (gain β R n) (by positivity) (hy n) hprev
      have hBn : B n ≤ η := hN n (by omega)
      have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg u)
      have hcancel : u^2*(gain β R n*D+B n*(C*D/u^2)) = (u^2*gain β R n+B n*C)*D := by
        field_simp [hu.ne']
        <;> ring
      rw [hcancel] at hh'
      exact hh'.trans (mul_le_mul_of_nonneg_right (add_le_add hg ((mul_le_mul_of_nonneg_right hBn hC).trans hηC)) hD.le)
  have hsum : 0 ≤ b (n+1)+d (n+1) := by linarith [(hb.2.2 (n+1)).1,(hd.2.2 (n+1)).1]
  rw [weightedX_abs_eq b d n hsum] at hfin
  change (u^2*(factWeight n*|b (n+1)-d (n+1)|/D))*(b (n+1)+d (n+1)) ≤ _
  apply (le_of_mul_le_mul_right ?_ hD)
  change (u^2*(factWeight n*|b (n+1)-d (n+1)|/D))*(b (n+1)+d (n+1))*D ≤ _
  have heq : (u^2*(factWeight n*|b (n+1)-d (n+1)|/D))*(b (n+1)+d (n+1))*D =
      u^2*(factWeight n*|b (n+1)-d (n+1)| *(b (n+1)+d (n+1))) := by
    field_simp [show D ≠ 0 from hD.ne'] <;> ring
  rw [heq]
  exact hfin

-- Uniform necessary conditions at any almost optimal coordinate in any pair.
set_option maxHeartbeats 1100000 in
theorem extremality_necessary (A β : ℝ) (hβ : 0 < β) (hA : β ≤ A) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, 1 < β*R → β*R-1 ≤ δ →
    ∀ b d : ℕ → ℝ, p878zl_admissible A β p878zk_flat b →
      p878zl_admissible A β p878zk_flat d → 0 < originality02_KDist R b d → ∀ n : ℕ,
      β/Real.exp 2-δ ≤ coordRatio β R b d n →
      |((n:ℝ)+1)*(β*R-1)/(β*R)-1| ≤ ε ∧
        b (n+1)+d (n+1)-2*β ≤ ε := by
  intro ε hε
  let L := β/Real.exp 2
  have hL : 0 < L := by dsimp [L]; positivity
  let c := ε^2/(2+ε)^2
  have hc : 0 < c := by dsimp [c]; positivity
  let e := min (ε*L/16) (β*L*c/16)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have he1 : e ≤ ε*L/16 := min_le_left _ _
  have he2 : e ≤ β*L*c/16 := min_le_right _ _
  obtain ⟨δ0,hδ0,hprofile⟩ := physical_profile_envelope A β e hβ hA he
  let δ := min δ0 (min (L/2) (min 1 (e/(6*β*L+2*β+1))))
  have hδ : 0 < δ := lt_min hδ0 (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have hδL : δ ≤ L/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδe : δ*(6*β*L+2*β+1) ≤ e := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨δ,hδ,?_⟩
  intro R hR huδ b d hb hd hD n hQ
  let z := β*R
  let u := z-1
  let t := ((n:ℝ)+1)*u/z
  let S := b (n+1)+d (n+1)
  let Q := coordRatio β R b d n
  have hu : 0 < u := by dsimp [u,z]; linarith
  have hz : 1 < z := hR
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hS : 2*β ≤ S := by dsimp [S]; linarith [(hb.2.2 (n+1)).1,(hd.2.2 (n+1)).1]
  change L-δ ≤ Q at hQ
  have hQ0 : L/2 ≤ Q := by linarith
  have hQp : 0 ≤ Q := by linarith
  have hu1 : u ≤ 1 := huδ.trans hδ1
  have hzu : z^2-1 ≤ 3*u := by
    have hh : u^2 ≤ u := by nlinarith [mul_nonneg hu.le (show 0≤1-u by linarith)]
    dsimp [u] at *
    nlinarith
  have hE : 2*β*L*(z^2-1)+2*β*δ+e ≤ 2*e := by
    have hh := mul_le_mul_of_nonneg_left hzu (show 0≤2*β*L by positivity)
    have hh' := mul_le_mul_of_nonneg_left (show u ≤ δ from huδ) (show 0≤6*β*L by positivity)
    nlinarith only [hh,hh',hδe,hδ.le]
  have hprof := hprofile R hR (huδ.trans (min_le_left _ _)) b d hb hd hD n
  change Q*S ≤ (2*β^2*z^2/Real.exp 2)*shape t+e at hprof
  have heq : 2*β^2*z^2/Real.exp 2=2*β*L*z^2 := by dsimp [L]; ring
  rw [heq,(shape_deficit t ht).1] at hprof
  have hQS : 2*β*(L-δ) ≤ Q*S := by
    exact (mul_le_mul_of_nonneg_left hQ (by positivity)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hS hQp])
  have hgap : 2*β*L*z^2*((t-1)/(t+1))^2 ≤ 2*e := by nlinarith only [hprof,hQS,hE]
  have hcoeff : 2*β*L ≤ 2*β*L*z^2 := by
    nlinarith [mul_nonneg (show 0≤2*β*L by positivity) (show 0≤z^2-1 by nlinarith)]
  have hrel : |t-1| ≤ ε := by
    apply shape_near_one t ε ht hε
    intro hh
    change c < ((t-1)/(t+1))^2 at hh
    have hstrict := mul_lt_mul_of_pos_left hh (show 0<2*β*L by positivity)
    have hweak := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ((t-1)/(t+1)))
    nlinarith only [hstrict,hweak,hgap,he2,show 0<β*L*c by positivity]
  have hSgap : (L/2)*(S-2*β) ≤ 2*e := by
    have hh := mul_le_mul_of_nonneg_right hQ0 (sub_nonneg.mpr hS)
    have hh' := mul_le_mul_of_nonneg_left hQ (show 0≤2*β by positivity)
    have hnn : 0 ≤ 2*β*L*z^2*((t-1)/(t+1))^2 := by positivity
    nlinarith only [hh,hh',hnn,hprof,hE]
  have hS' : S-2*β ≤ ε := by
    by_contra! hbad
    have hh := mul_lt_mul_of_pos_left hbad (show 0<L/2 by positivity)
    nlinarith only [hh,hSgap,he1,show 0<ε*L by positivity]
  exact ⟨hrel,hS'⟩

#print axioms weightedX_abs_eq
#print axioms finite_head_control
#print axioms physical_profile_envelope
#print axioms extremality_necessary
end
end Lanzarini.Originality09
