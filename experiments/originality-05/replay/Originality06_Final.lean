import Originality06_Sharp
namespace Lanzarini.Originality06
open Originality05C Originality05D
noncomputable section

def bestConstant (A β R : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ validConstant A β R C}

theorem bestConstant_quadratic (A β : ℝ) (hβ : 0 < β) (hA : β < A) :
    ∃ c M δ : ℝ, 0 < c ∧ 0 < M ∧ 0 < δ ∧
      ∀ R : ℝ, 1 < β*R → β*R-1 ≤ δ →
        c/(β*R-1)^2 ≤ bestConstant A β R ∧
        bestConstant A β R ≤ M/(β*R-1)^2 := by
  obtain ⟨c,δ,hc,hδ,hlow⟩ := physical_factorial_quadratic_lower A β hβ hA
  obtain ⟨U,hU,hup⟩ := physical_factorial_explicit_upper A β hβ hA.le
  refine ⟨c/9,7*(U+1),min (δ/3) (1/3),by positivity,by positivity,lt_min (by positivity) (by norm_num),?_⟩
  intro R hR hsmall
  let u := β*R-1
  let x := (β*R)^2-1
  have hu : 0<u := by dsimp [u]; linarith
  have hu1 : u ≤ 1/3 := hsmall.trans (min_le_right _ _)
  have huδ : u ≤ δ/3 := hsmall.trans (min_le_left _ _)
  have hx : 0<x := by dsimp [x]; nlinarith
  have hxe : x=u*(u+2) := by dsimp [x,u]; ring
  have hxu : u ≤ x := by rw [hxe]; nlinarith
  have hx3 : x ≤ 3*u := by
    rw [hxe]
    nlinarith [mul_nonneg hu.le (show 0≤1-u by linarith)]
  have hxδ : x ≤ δ := by linarith
  let S := {C : ℝ | 0 ≤ C ∧ validConstant A β R C}
  let C0 := U*(1+6/x^2)
  have hC0 : C0 ∈ S := ⟨by dsimp [C0]; positivity, hup R hR⟩
  have hne : S.Nonempty := ⟨C0,hC0⟩
  have hbd : BddBelow S := ⟨0,fun _ h => h.1⟩
  change c/9/u^2 ≤ sInf S ∧ sInf S ≤ 7*(U+1)/u^2
  constructor
  · apply le_csInf hne
    intro C hC
    have hh := hlow R C hR hxδ hC.1 hC.2
    have he : x^2 ≤ 9*u^2 := by
      have hh := pow_le_pow_left₀ hx.le hx3 2
      nlinarith
    calc
      _ = c/(9*u^2) := by ring
      _ ≤ c/x^2 := div_le_div_of_nonneg_left hc.le (by positivity) he
      _ ≤ _ := hh
  · apply (csInf_le hbd hC0).trans
    have he : 6/x^2 ≤ 6/u^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hu.le hxu 2)
    have hu2 : u^2≤1 := by nlinarith
    have ht : 1≤1/u^2 := (le_div_iff₀ (by positivity : 0<u^2)).mpr (by simpa using hu2)
    calc
      C0 ≤ U*(1/u^2+6/u^2) := mul_le_mul_of_nonneg_left (add_le_add ht he) hU
      _ = 7*U/u^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

#print axioms bestConstant_quadratic
end
end Lanzarini.Originality06
