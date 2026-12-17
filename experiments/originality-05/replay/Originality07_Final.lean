import Originality07_Physical
namespace Lanzarini.Originality07
open Originality06
noncomputable section
set_option maxHeartbeats 800000 in

-- Right-hand limit expressed without a filter convention:
-- for every error eps there is a uniform (A,beta,eps)-dependent neighbourhood.
theorem bestConstant_exact_limit (A β : ℝ) (hβ : 0 < β) (hA : β < A) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, 1 < β * R → β * R-1 ≤ δ →
      |(β * R-1)^2 * bestConstant A β R - β/Real.exp 2| < ε := by
  intro ε hε
  let L := β/Real.exp 2
  have hL : 0 < L := by dsimp [L]; positivity
  let η := min (1/8:ℝ) (ε/(16 * (L+1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η ≤ 1/8 := min_le_left _ _
  have hη1 : η < 1 := by linarith
  have hηε : η ≤ ε/(16 * (L+1)) := min_le_right _ _
  have hηε' := (le_div_iff₀ (by positivity : 0 < 16 * (L+1))).mp hηε
  have hLη : 7 * L * η < ε := by nlinarith
  let a := β+min ((A-β)/2) (β * η)
  have ha : β < a := by dsimp [a]; have := lt_min (show 0 < (A-β)/2 by linarith) (mul_pos hβ hη); linarith
  have haA : a ≤ A := by dsimp [a]; linarith [min_le_left ((A-β)/2) (β * η)]
  have haη : a ≤ β * (1+η) := by dsimp [a]; linarith [min_le_right ((A-β)/2) (β * η)]
  obtain ⟨H,hH,hup⟩ := physical_sharp_upper A β η hβ hA.le hη hη1
  obtain ⟨δ0,hδ0,hlow⟩ := physical_sharp_lower A β a η hβ ha haA hη
  let δ := min δ0 (min η (L/(H+1)))
  have hδ : 0 < δ := lt_min hδ0 (lt_min hη (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro R hR huδ
  let u := β * R-1
  have hu : 0 < u := by dsimp [u]; linarith
  have huη : u ≤ η := huδ.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have huH : u ≤ L/(H+1) := huδ.trans (le_trans (min_le_right _ _) (min_le_right _ _))
  have hu0 : u ≤ δ0 := huδ.trans (min_le_left _ _)
  have hu1 : u ≤ 1 := by linarith
  have hHsmall : u^2 * H ≤ L := by
    have hh := (le_div_iff₀ (by positivity : 0 < H+1)).mp huH
    have hsq : u^2 ≤ u := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu1)]
    nlinarith [mul_le_mul_of_nonneg_right hsq hH]
  have hZ : (β * R)^2 ≤ (1+η)^2 := by
    apply pow_le_pow_left₀ (by linarith) _ _
    dsimp [u] at huη
    linarith
  have hratio : (1+η)^2 ≤ (1+5 * η) * (1-η) := by
    nlinarith [mul_nonneg hη.le (show 0 ≤ 1/3-η by linarith)]
  have htail : u^2 * (β * (β * R)^2/(Real.exp 2 * u^2 * (1-η))) ≤ L * (1+5 * η) := by
    have he : u^2 * (β * (β * R)^2/(Real.exp 2 * u^2 * (1-η))) = L * ((β * R)^2/(1-η)) := by
      dsimp [L]
      field_simp
      <;> ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hL.le
    exact (div_le_iff₀ (by linarith : 0 < 1-η)).mpr (hZ.trans hratio)
  have hupper : u^2 * bestConstant A β R ≤ L * (1+5 * η) := by
    have hh := mul_le_mul_of_nonneg_left (hup R hR) (sq_nonneg u)
    change u^2 * bestConstant A β R ≤ u^2 * max H (β * (β * R)^2/(Real.exp 2 * u^2 * (1-η))) at hh
    by_cases h : H ≤ β * (β * R)^2/(Real.exp 2 * u^2 * (1-η))
    · rw [max_eq_right h] at hh
      exact hh.trans htail
    · rw [max_eq_left (le_of_not_ge h)] at hh
      exact hh.trans (hHsmall.trans (by nlinarith))
  have ha0 : 0 < a := hβ.trans ha
  let F := (1+(a/β)^2 * η) * (a+β)
  have hF : 0 < F := by dsimp [F]; positivity
  have haD : a/β ≤ 1+η := (div_le_iff₀ hβ).mpr (by linarith)
  have hT : (a/β)^2 ≤ (1+η)^2 := pow_le_pow_left₀ (by positivity) haD 2
  have hT' : (a/β)^2 ≤ 2 := by nlinarith [mul_nonneg hη.le (show 0 ≤ 1/8-η by linarith)]
  have hFa : 1+(a/β)^2 * η ≤ 1+2 * η := add_le_add_left (mul_le_mul_of_nonneg_right hT' hη.le) 1
  have hFb : a+β ≤ β * (2+η) := by linarith
  have hFupper : F ≤ 2 * β * (1+4 * η) := by
    calc
      F ≤ (1+2 * η) * (β * (2+η)) := mul_le_mul hFa hFb (by positivity) (by positivity)
      _ ≤ _ := by
        have hh : (1+2 * η) * (2+η) ≤ 2 * (1+4 * η) := by
          nlinarith [mul_nonneg hη.le (show 0 ≤ 1/8-η by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hh hβ.le]
  have hnumer : 2 * (1-3 * η) ≤ 2 * (1-u)^2-u := by nlinarith [sq_nonneg u]
  have hnumpos : 0 ≤ 2 * (1-3 * η) := by linarith
  have hlower : L * (1-7 * η) ≤ u^2 * bestConstant A β R := by
    have hh : β^2 * (2 * (1-u)^2-u)/(Real.exp 2 * F) ≤ u^2 * bestConstant A β R := by
      simpa only [F,u,mul_assoc] using hlow R hR hu0
    apply le_trans _ hh
    calc
      _ ≤ L * ((1-3 * η)/(1+4 * η)) := by
        apply mul_le_mul_of_nonneg_left _ hL.le
        apply (le_div_iff₀ (by positivity : 0 < 1+4 * η)).mpr
        nlinarith [sq_nonneg η]
      _ = β^2 * (2 * (1-3 * η))/(Real.exp 2 * (2 * β * (1+4 * η))) := by
        dsimp [L]
        field_simp
        <;> ring
      _ ≤ β^2 * (2 * (1-3 * η))/(Real.exp 2 * F) :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg β) hnumpos) (by positivity)
          (mul_le_mul_of_nonneg_left hFupper (by positivity))
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnumer (sq_nonneg β)) (by positivity)
  change |u^2 * bestConstant A β R-L| < ε
  exact abs_lt.mpr ⟨by nlinarith only [hlower,hLη],by nlinarith only [hupper,hLη,mul_nonneg hL.le hη.le]⟩

#print axioms bestConstant_exact_limit
end
end Lanzarini.Originality07
