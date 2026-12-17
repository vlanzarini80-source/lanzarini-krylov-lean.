import Originality08_Scalar
namespace Lanzarini.Originality09
open Originality07
noncomputable section

def shape (t : ℝ) : ℝ := 4*t/(t+1)^2

theorem shape_deficit (t : ℝ) (ht : 0 ≤ t) :
    shape t = 1-((t-1)/(t+1))^2 ∧ 0 ≤ shape t ∧ shape t ≤ 1 := by
  have he : shape t = 1-((t-1)/(t+1))^2 := by
    unfold shape
    field_simp [show t+1 ≠ 0 by linarith]
    <;> ring
  exact ⟨he,by unfold shape; positivity,by rw [he]; nlinarith [sq_nonneg ((t-1)/(t+1))]⟩

theorem shape_exp_bound (t : ℝ) (ht : 0 ≤ t) :
    t^2 ≤ shape t * Real.exp (2*t-2) := by
  have he := exp_square_bound ((t+1)/2) (by linarith)
  have he' : ((t+1)/2)^2 ≤ Real.exp (t-1) := by convert he using 1 <;> ring
  have ht1 : t ≤ Real.exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  have hs := (shape_deficit t ht).2.1
  have h1 : t ≤ shape t * Real.exp (t-1) := by
    have h := mul_le_mul_of_nonneg_left he' hs
    have hcancel : shape t*((t+1)/2)^2=t := by
      unfold shape
      field_simp [show t+1 ≠ 0 by linarith]
      <;> ring
    rwa [hcancel] at h
  calc
    _ = t*t := by ring
    _ ≤ (shape t * Real.exp (t-1))*Real.exp (t-1) := mul_le_mul h1 ht1 ht (mul_nonneg hs (Real.exp_pos _).le)
    _ = _ := by rw [mul_assoc,←Real.exp_add,show t-1+(t-1)=2*t-2 by ring]

-- The optimum has a quantitative, non-flat depth profile.
theorem gain_profile_upper (β R : ℝ) (h : 1 < β*R) (n : ℕ) :
    (β*R-1)^2*scalarGain β R n ≤
      (2*β^2*(β*R)^2/Real.exp 2)*shape (((n:ℝ)+1)*(β*R-1)/(β*R)) := by
  let z := β*R
  let u := z-1
  let r := u/z
  let p : ℝ := (n:ℝ)+1
  let t := p*r
  have hz : 0<z := by dsimp [z]; linarith
  have hu : 0<u := by dsimp [u,z]; linarith
  have hr : 0<r := by dsimp [r]; positivity
  have hp : 0<p := by dsimp [p]; positivity
  have ht : 0≤t := by dsimp [t]; positivity
  have hs := (shape_deficit t ht).2.1
  have hlog : r ≤ Real.log z := by
    have hh := log_lower_critical u hu
    have he : 1+u=z := by dsimp [u]; ring
    rw [he] at hh
    exact hh
  have he : z^(2*(n+1))=Real.exp (2*p*Real.log z) := by
    rw [←Real.exp_log hz,←Real.exp_nat_mul]
    congr 1
    dsimp [p]
    push_cast
    simp only [Real.log_exp]
  have hex : Real.exp (2*t) ≤ z^(2*(n+1)) := by
    rw [he]
    apply Real.exp_le_exp.mpr
    dsimp [t]
    nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ p by positivity)]
  have hsq := shape_exp_bound t ht
  have hsq' : t^2*Real.exp 2 ≤ shape t*Real.exp (2*t) := by
    calc
      _ ≤ (shape t*Real.exp (2*t-2))*Real.exp 2 := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := by rw [mul_assoc,←Real.exp_add,show 2*t-2+2=2*t by ring]
  have hpow : t^2*Real.exp 2 ≤ shape t*z^(2*(n+1)) := hsq'.trans (mul_le_mul_of_nonneg_left hex hs)
  have hnum : β^2*p*(2*p-1) ≤ 2*β^2*p^2 := by nlinarith [mul_nonneg (sq_nonneg β) hp.le]
  have hbound : 2*β^2*p^2/z^(2*(n+1)) ≤ 2*β^2*shape t/(Real.exp 2*r^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hpow (show 0≤2*β^2 by positivity)
    dsimp [t] at hh
    nlinarith only [hh]
  have hquot : scalarGain β R n ≤ 2*β^2*shape t/(Real.exp 2*r^2) := by
    calc
      scalarGain β R n = β^2*p*(2*p-1)/z^(2*(n+1)) := by unfold scalarGain; dsimp [p,z]; ring
      _ ≤ 2*β^2*p^2/z^(2*(n+1)) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := hbound
  have hh := mul_le_mul_of_nonneg_left hquot (sq_nonneg u)
  have hcancel : u^2*(2*β^2*shape t/(Real.exp 2*r^2)) = (2*β^2*z^2/Real.exp 2)*shape t := by
    dsimp [r]
    field_simp [hu.ne',hz.ne']
    <;> ring
  rw [hcancel] at hh
  convert hh using 1 <;> dsimp [t,r,p,u,z] <;> ring

-- Inverse control of the relative deficit, without any compactness hypothesis.
theorem shape_near_one (t e : ℝ) (ht : 0 ≤ t) (he : 0 < e)
    (hgap : e^2/(2+e)^2 < ((t-1)/(t+1))^2 → False) :
    |t-1| ≤ e := by
  by_contra! h
  have hte : 0 < t+1 := by linarith
  have hden : 0 < 2+e := by linarith
  have hrel : e/(2+e) < |t-1|/(t+1) := by
    apply (div_lt_div_iff₀ hden hte).mpr
    rcases le_or_gt 1 t with h1|h1
    · rw [abs_of_nonneg (by linarith : 0 ≤ t-1)] at *
      nlinarith only [h, mul_pos he (show 0<t-1-e by linarith)]
    · rw [abs_of_nonpos (by linarith : t-1 ≤ 0)] at *
      nlinarith [mul_nonneg he.le (show 0≤1-t by linarith)]
  apply hgap
  have h0 : 0 ≤ e/(2+e) := by positivity
  have hh := pow_lt_pow_left₀ hrel h0 (by norm_num : (2:ℕ) ≠ 0)
  rw [div_pow,div_pow,sq_abs] at hh
  simpa only [div_pow] using hh

#print axioms shape_deficit
#print axioms shape_exp_bound
#print axioms gain_profile_upper
#print axioms shape_near_one
end
end Lanzarini.Originality09
