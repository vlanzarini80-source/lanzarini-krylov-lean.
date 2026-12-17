import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
namespace Lanzarini.Originality07
noncomputable section

def scalarGain (β R : ℝ) (q : ℕ) : ℝ :=
  β^2*((q:ℝ)+1)*(2*(q:ℝ)+1)/(β*R)^(2*(q+1))

theorem exp_square_bound (t : ℝ) (ht : 0≤t) :
    t^2 ≤ Real.exp (2*t-2) := by
  have h : t ≤ Real.exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  calc
    _ ≤ (Real.exp (t-1))^2 := pow_le_pow_left₀ ht h 2
    _ = _ := by rw [pow_two,←Real.exp_add]; congr 1; ring

theorem log_lower_critical (u : ℝ) (hu : 0<u) :
    u/(1+u) ≤ Real.log (1+u) := by
  have hz : 0<1+u := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0<(1+u)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have he : (1+u)⁻¹-1 = -(u/(1+u)) := by field_simp; ring
  rw [he] at h
  linarith

theorem gain_sharp_upper (β R : ℝ) (h : 1<β*R) (n : ℕ) :
    scalarGain β R n ≤ 2*β^2*(β*R)^2/(Real.exp 2*(β*R-1)^2) := by
  let z := β*R
  let u := z-1
  let r := u/z
  let p : ℝ := (n:ℝ)+1
  have hz : 0<z := by dsimp [z]; linarith
  have hu : 0<u := by dsimp [u,z]; linarith
  have hr : 0<r := by dsimp [r]; positivity
  have hp : 0<p := by dsimp [p]; positivity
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
  have hex : Real.exp (2*p*r) ≤ z^(2*(n+1)) := by
    rw [he]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hsq := exp_square_bound (p*r) (by positivity)
  have hsq' : (p*r)^2*Real.exp 2 ≤ Real.exp (2*p*r) := by
    calc
      _ ≤ Real.exp (2*(p*r)-2)*Real.exp 2 := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have hpow : p^2*(Real.exp 2*r^2) ≤ z^(2*(n+1)) := by
    convert hsq'.trans hex using 1 <;> ring
  have hnum : β^2*p*(2*p-1) ≤ 2*β^2*p^2 := by nlinarith [mul_nonneg (sq_nonneg β) hp.le]
  have hbound : 2*β^2*p^2/z^(2*(n+1)) ≤ 2*β^2/(Real.exp 2*r^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpow (show 0≤2*β^2 by positivity)]
  have heq : 2*β^2/(Real.exp 2*r^2)=2*β^2*z^2/(Real.exp 2*u^2) := by
    dsimp [r]
    field_simp
  calc
    scalarGain β R n = β^2*p*(2*p-1)/z^(2*(n+1)) := by unfold scalarGain; dsimp [p,z]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := hbound.trans_eq heq

theorem gain_floor_lower (β R : ℝ) (h : 1<β*R) (hu1 : β*R-1≤1/2) :
    let u := β*R-1
    let p := ⌊1/u⌋₊
    0<p ∧ β^2*(2*(1-u)^2-u)/Real.exp 2 ≤ u^2*scalarGain β R (p-1) := by
  dsimp only
  let u := β*R-1
  let p := ⌊1/u⌋₊
  have hu : 0<u := by dsimp [u]; linarith
  have hf : (p:ℝ)≤1/u := Nat.floor_le (by positivity)
  have hf' : 1/u<(p:ℝ)+1 := Nat.lt_floor_add_one _
  have hpU : (p:ℝ)*u≤1 := (le_div_iff₀ hu).mp hf
  have hpL : 1-u≤(p:ℝ)*u := by
    have hh := (div_lt_iff₀ hu).mp hf'
    nlinarith
  have hp : 0<p := by
    by_contra! hzero
    have he : p=0 := by omega
    rw [he] at hpL
    simp at hpL
    dsimp [u] at hpL
    linarith
  refine ⟨hp,?_⟩
  have hcast : ((p-1:ℕ):ℝ)+1=p := by rw [Nat.cast_sub (by omega)]; norm_num
  have hp2 : 2*((p:ℝ)*u)^2-u*((p:ℝ)*u) ≥ 2*(1-u)^2-u := by
    have hsq := pow_le_pow_left₀ (show 0≤1-u by dsimp [u]; linarith) hpL 2
    nlinarith [mul_le_mul_of_nonneg_left hpU hu.le]
  have hnum : 0≤β^2*(2*(1-u)^2-u) := by
    have hu' : u≤1/2 := hu1
    apply mul_nonneg (sq_nonneg β)
    nlinarith [sq_nonneg (u-1/2)]
  have hexp : (β*R)^(2*p) ≤ Real.exp 2 := by
    calc
      _ ≤ (Real.exp u)^(2*p) := pow_le_pow_left₀ (by linarith) (by
        dsimp [u]; linarith [Real.add_one_le_exp (β*R-1)]) _
      _ = Real.exp ((2*p:ℕ)*u) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
  unfold scalarGain
  rw [show p-1+1=p by omega]
  have hcast' : 2*((p-1:ℕ):ℝ)+1=2*(p:ℝ)-1 := by linarith
  rw [hcast,hcast']
  calc
    _ ≤ β^2*(2*((p:ℝ)*u)^2-u*((p:ℝ)*u))/Real.exp 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (sq_nonneg β)) (by positivity)
    _ ≤ β^2*(2*((p:ℝ)*u)^2-u*((p:ℝ)*u))/(β*R)^(2*p) :=
      div_le_div_of_nonneg_left (hnum.trans (mul_le_mul_of_nonneg_left hp2 (sq_nonneg β))) (by positivity) hexp
    _ = _ := by ring

#print axioms exp_square_bound
#print axioms log_lower_critical
#print axioms gain_sharp_upper
#print axioms gain_floor_lower
end
end Lanzarini.Originality07
