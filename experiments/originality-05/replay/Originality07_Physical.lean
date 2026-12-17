import Originality07_Tail
import Originality07_Scalar
import Originality07_Norm
namespace Lanzarini.Originality07
open Finset
open Originality05C Originality05D Originality06
noncomputable section

theorem scalarGain_eq (β R : ℝ) (n : ℕ) : scalarGain β R n = gain β R n := rfl

theorem gain_head (β R : ℝ) (h : 1 < β * R) (N n : ℕ) (hn : n < N) :
    gain β R n ≤ β^2 * ((N:ℝ)+1) * (2 * (N:ℝ)+1) := by
  unfold gain
  have hp : 1 ≤ (β * R)^(2 * (n+1)) := one_le_pow₀ h.le
  have hh : β^2 * ((n:ℝ)+1) * (2 * (n:ℝ)+1) ≤ β^2 * ((N:ℝ)+1) * (2 * (N:ℝ)+1) := by
    have hc : (n:ℝ) ≤ N := by exact_mod_cast hn.le
    gcongr
  exact (div_le_self (by positivity) hp).trans hh

theorem physical_sharp_upper (A β η : ℝ) (hβ : 0 < β) (hA : β ≤ A)
    (hη : 0 < η) (hη1 : η < 1) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ R : ℝ, 1 < β * R →
      bestConstant A β R ≤ max H (β * (β * R)^2/(Real.exp 2 * (β * R-1)^2 * (1-η))) := by
  let T := (A/β)^2
  have hT : 1 ≤ T := by
    have hh : 1 ≤ A/β := (le_div_iff₀ hβ).mpr (by simpa using hA)
    dsimp [T]; nlinarith
  obtain ⟨N,hN⟩ := row_small T η hT hη
  let B := rowSum T
  have hB : ∀ n, 0 ≤ B n := by
    intro n
    dsimp [B,rowSum,rowTerm]
    exact sum_nonneg (fun _ _ => by positivity)
  let Y0 := β^2 * ((N:ℝ)+1) * (2 * (N:ℝ)+1)
  let H := headBound B Y0 N
  have hH : 0 ≤ H := by
    have hh := headBound_lower B Y0 (by positivity) hB N
    dsimp [H]
    linarith [show 0 ≤ Y0 by dsimp [Y0]; positivity]
  refine ⟨H/(2 * β),by positivity,?_⟩
  intro R hR
  let Y := 2 * β^2 * (β * R)^2/(Real.exp 2 * (β * R-1)^2)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  let C := max H (Y/(1-η))/(2 * β)
  have hC : 0 ≤ C := div_nonneg (hH.trans (le_max_left _ _)) (by positivity)
  have hv : validConstant A β R C := by
    intro b d hb hd n
    let D := originality02_KDist R b d
    have hR0 : 0 ≤ R := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hβ.le h.le; linarith
    have hD : 0 ≤ D := observation_nonneg A β R hβ hR0 b d hb hd
    have hy (q : ℕ) : |weightedY b d q| ≤ gain β R q * D := by
      convert weightedY_bound A β R hβ hR b d hb hd q using 1 <;> unfold gain <;> push_cast <;> ring
    have htri := triangle_sharp B N η Y0 Y hB hη.le hη1 (by positivity) hY hN
      D (weightedX b d) (weightedY b d) (weightedL b d) hD
      (fun q hq => (hy q).trans (mul_le_mul_of_nonneg_right (gain_head β R hR N q hq) hD))
      (fun q => (hy q).trans (mul_le_mul_of_nonneg_right (by rw [←scalarGain_eq]; exact gain_sharp_upper β R hR q) hD))
      (fun q => weighted_row_bound T (weightedL b d) q (weightedL_bound A β hβ b d hb hd q))
      (normalized_secant A β hβ b d hb hd) n
    unfold weightedX at htri
    rw [abs_mul,abs_of_pos (factWeight_pos n)] at htri
    exact squared_to_ordinary β (b (n+1)) (d (n+1)) (factWeight n) D _ hβ
      (hb.2.2 (n+1)).1 (hd.2.2 (n+1)).1 (factWeight_pos n).le htri
  have hbest : bestConstant A β R ≤ C := csInf_le ⟨0,fun _ h => h.1⟩ ⟨hC,hv⟩
  apply hbest.trans
  dsimp [C]
  have he : Y/(1-η)/(2 * β) = β * (β * R)^2/(Real.exp 2 * (β * R-1)^2 * (1-η)) := by
    dsimp [Y]
    field_simp
    <;> ring
  rw [←he]
  by_cases hh : H ≤ Y/(1-η)
  · rw [max_eq_right hh,max_eq_right (div_le_div_of_nonneg_right hh (by positivity))]
  · rw [max_eq_left (le_of_not_ge hh),max_eq_left (div_le_div_of_nonneg_right (le_of_not_ge hh) (by positivity))]

theorem physical_sharp_lower (A β a η : ℝ) (hβ : 0 < β) (ha : β < a) (hA : a ≤ A) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, 1 < β * R → β * R-1 ≤ δ →
      β^2 * (2 * (1-(β * R-1))^2-(β * R-1))/
        (Real.exp 2 * (1+(a/β)^2 * η) * (a+β)) ≤
        (β * R-1)^2 * bestConstant A β R := by
  obtain ⟨N,hN⟩ := bump_norm_sharp a β η hβ ha.le hη
  let δ := 1/(8 * ((N:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro R hR huδ
  let u := β * R-1
  have hu : 0 < u := by dsimp [u]; linarith
  have ha0 : 0 < a := hβ.trans ha
  have hu8 : u ≤ 1/8 := by
    apply huδ.trans
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 8 * ((N:ℝ)+1))).mpr
    linarith [show 0 ≤ (N:ℝ) by positivity]
  have hR0 : 0 < R := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hβ.le h.le; linarith
  have hR2 : (β * R)^2 ≤ 3/2 := by
    have h1 : β * R ≤ 9/8 := by dsimp [u] at hu8; linarith
    nlinarith [mul_nonneg (show 0 ≤ 9/8-β * R by linarith) (show 0 ≤ 9/8+β * R by linarith)]
  let p := ⌊1/u⌋₊
  let m := p-1
  obtain ⟨hp,hgain⟩ := gain_floor_lower β R hR (show β * R-1 ≤ 1/2 by dsimp [u] at hu8; linarith)
  change 0 < p at hp
  change β^2 * (2 * (1-u)^2-u)/Real.exp 2 ≤ u^2 * scalarGain β R m at hgain
  rw [scalarGain_eq] at hgain
  have hpN : N ≤ p := by
    have hh : u * (8 * ((N:ℝ)+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp huδ
    have hf : 1/u < (p:ℝ)+1 := Nat.lt_floor_add_one _
    have hf' := (div_lt_iff₀ hu).mp hf
    by_contra! h
    have hc : (p:ℝ)+1 ≤ N := by exact_mod_cast (show p+1 ≤ N by omega)
    have hmul := mul_le_mul_of_nonneg_right hc hu.le
    nlinarith [mul_nonneg (show 0 ≤ (N:ℝ) by positivity) hu.le]
  let b := bumpChain a β m
  let d := baseChain β
  let W := factWeight m * (a-β)
  let F := (1+(a/β)^2 * η) * (a+β)
  have hW : 0 < W := mul_pos (factWeight_pos m) (sub_pos.mpr ha)
  have hF : 0 < F := by dsimp [F]; positivity
  have hb : p878zl_admissible A β p878zk_flat b := by
    have h := bump_admissible a β hβ ha.le m
    exact ⟨h.1,fun n => (h.2.1 n).trans hA,fun n => ⟨(h.2.2 n).1,(h.2.2 n).2.trans hA⟩⟩
  have hd : p878zl_admissible A β p878zk_flat d := base_admissible A β hβ (ha.le.trans hA)
  have hnorm := hN R hR0 hR2 m (by dsimp [m]; omega)
  have hnorm' : originality02_KDist R b d * gain β R m ≤ F * W := by
    convert hnorm using 1 <;> dsimp [F,W,b,d] <;> ring
  let S := {C : ℝ | 0 ≤ C ∧ validConstant A β R C}
  obtain ⟨C0,hC0,hv0⟩ := physical_factorial_multibond A β R hβ (ha.le.trans hA) hR
  have hne : S.Nonempty := ⟨C0,hC0,hv0⟩
  have hbound : gain β R m/F ≤ bestConstant A β R := by
    change _ ≤ sInf S
    apply le_csInf hne
    intro C hC
    have hv := hC.2 b d hb hd m
    have hv' : W ≤ C * originality02_KDist R b d := by
      simpa [W,b,d,bumpChain,baseChain,abs_of_pos (sub_pos.mpr ha)] using hv
    have hh : W * gain β R m ≤ C * (F * W) := calc
      _ ≤ (C * originality02_KDist R b d) * gain β R m :=
        mul_le_mul_of_nonneg_right hv' (gain_pos β R hβ hR0 m).le
      _ = C * (originality02_KDist R b d * gain β R m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm' hC.1
    apply (div_le_iff₀ hF).mpr
    apply (mul_le_mul_right hW).mp
    convert hh using 1 <;> ring
  have h1 := div_le_div_of_nonneg_right hgain hF.le
  have h2 := mul_le_mul_of_nonneg_left hbound (sq_nonneg u)
  rw [mul_assoc (Real.exp 2)]
  change β^2 * (2 * (1-u)^2-u)/(Real.exp 2 * F) ≤ u^2 * bestConstant A β R
  convert h1.trans (show u^2 * gain β R m/F ≤ u^2 * bestConstant A β R by
    convert h2 using 1 <;> ring) using 1 <;> ring

#print axioms scalarGain_eq
#print axioms gain_head
#print axioms physical_sharp_upper
#print axioms physical_sharp_lower
end
end Lanzarini.Originality07
