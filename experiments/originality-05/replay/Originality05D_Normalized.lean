import Originality05D_Secant
import Originality05C_Forcing
import Originality05_NormBridge
namespace Lanzarini.Originality05D
open Finset
open Originality05C
noncomputable section

def factWeight (q : ℕ) : ℝ := 1/(q.factorial:ℝ)^2

def weightedX (b d : ℕ → ℝ) (q : ℕ) : ℝ := factWeight q*sqGap b d q

def weightedY (b d : ℕ → ℝ) (q : ℕ) : ℝ :=
  factWeight q*rawGap b d q/meanJ b d q (Fin.last q)

def weightedL (b d : ℕ → ℝ) (q j : ℕ) : ℝ :=
  if h : j<q then (meanJ b d q ⟨j,by omega⟩/meanJ b d q (Fin.last q)) *
    (factWeight q/factWeight j) else 0

theorem factWeight_pos (q : ℕ) : 0<factWeight q := by unfold factWeight; positivity

theorem weight_ratio (q j : ℕ) :
    factWeight q/factWeight j = ((j.factorial:ℝ)/(q.factorial:ℝ))^2 := by
  unfold factWeight
  field_simp
  <;> ring

theorem weightedL_bound (A β : ℝ) (hβ : 0<β) (b d : ℕ → ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (q j : ℕ) (hj : j<q) :
    |weightedL b d q j| ≤ rowTerm ((A/β)^2) (q+1) (q-j) := by
  rw [weightedL,dif_pos hj,weight_ratio,abs_mul,abs_of_nonneg (a := ((j.factorial:ℝ)/(q.factorial:ℝ))^2) (sq_nonneg _)]
  have he := meanJacobian_ratio A β hβ b d hb hd q ⟨j,by omega⟩
  apply (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq
  unfold jacBound rowTerm
  simp only
  rw [show q+1-1-j=q-j by omega,show q+1-(q-j)-1=j by omega, ← pow_mul]
  have h : ((q+1-j:ℕ):ℝ) = (q-j:ℕ)+1 := by exact_mod_cast (show q+1-j=(q-j)+1 by omega)
  rw [h,show q+1-1=q by omega]

theorem normalized_secant (A β : ℝ) (hβ : 0<β) (b d : ℕ → ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d) (q : ℕ) :
    weightedX b d q + ∑ j ∈ range q, weightedL b d q j*weightedX b d j = weightedY b d q := by
  let P := meanJ b d q (Fin.last q)
  have hp : P≠0 := (mean_pivot_pos A β hβ b d hb hd q).ne'
  have hsec := physical_secant A β hβ b d hb hd q
  rw [Fin.sum_univ_castSucc] at hsec
  have he : (∑ j ∈ range q, weightedL b d q j*weightedX b d j) =
      ∑ j : Fin q, (factWeight q/P)*(meanJ b d q j.castSucc*sqGap b d j.val) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j hj
    rw [weightedL,dif_pos j.isLt,weightedX]
    have hW : factWeight j.val≠0 := (factWeight_pos _).ne'
    have hFin : (⟨j.val,by omega⟩ : Fin (q+1))=j.castSucc := Fin.ext rfl
    rw [hFin]
    change (meanJ b d q j.castSucc/P)*(factWeight q/factWeight j.val)*
      (factWeight j.val*sqGap b d j.val) = _
    field_simp
  rw [he,← mul_sum,weightedX,weightedY,hsec]
  change factWeight q*sqGap b d q + factWeight q/P*(∑ j : Fin q, meanJ b d q j.castSucc*sqGap b d j.castSucc.val) =
    factWeight q*((∑ j : Fin q, meanJ b d q j.castSucc*sqGap b d j.castSucc.val)+P*sqGap b d q)/P
  field_simp
  <;> ring

theorem observation_nonneg (A β R : ℝ) (hβ : 0<β) (hR : 0≤R) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d) :
    0≤originality02_KDist R b d :=
  le_trans (by positivity) (originality05_KDist_controls_raw A β R hβ hR b d hb hd 0)

theorem weightedY_bound (A β R : ℝ) (hβ : 0<β) (hR : 1<β*R) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d) (q : ℕ) :
    |weightedY b d q| ≤ (β^2*((q+1:ℕ):ℝ)*(2*((q+1:ℕ):ℝ)-1)/(β*R)^(2*(q+1)))*originality02_KDist R b d := by
  have hR0 : 0<R := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hβ.le h; linarith
  let D := originality02_KDist R b d
  let P := meanJ b d q (Fin.last q)
  let F : ℝ := ((2*(q+1)).factorial:ℝ)
  let Rp : ℝ := R^(2*(q+1))
  let P0 : ℝ := pivotWeight q*(β^2)^q
  have hD : 0≤D := observation_nonneg A β R hβ hR0.le b d hb hd
  have hP0 : 0<P0 := mul_pos (pivotWeight_pos _) (by positivity)
  have hP : P0≤P := mean_pivot_lower A β hβ b d hb hd q
  have hPp : 0<P := hP0.trans_le hP
  have hF : 0<F := by dsimp [F]; positivity
  have hRp : 0<Rp := by dsimp [Rp]; positivity
  have hraw : |rawGap b d q| * Rp / F ≤ D := originality05_KDist_controls_raw A β R hβ hR0.le b d hb hd (q+1)
  have hraw' : |rawGap b d q|≤D*F/Rp := (le_div_iff₀ hRp).mpr ((div_le_iff₀ hF).mp hraw)
  rw [weightedY,abs_div,abs_of_pos hPp,abs_mul,abs_of_pos (factWeight_pos _)]
  calc
    _ ≤ (factWeight q*(D*F/Rp))/P := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hraw' (factWeight_pos _).le) hPp.le
    _ ≤ (factWeight q*(D*F/Rp))/P0 :=
      div_le_div_of_nonneg_left (mul_nonneg (factWeight_pos _).le (div_nonneg (mul_nonneg hD hF.le) hRp.le)) hP0 hP
    _ = _ := by
      dsimp [P0,F,Rp,factWeight,pivotWeight,D]
      rw [pivot_factorial_identity q]
      have hB : β≠0 := hβ.ne'
      have hR' : R≠0 := hR0.ne'
      have hC : ((2*q).choose q:ℝ)≠0 := by
        exact_mod_cast (Nat.choose_pos (by omega : q≤2*q)).ne'
      rw [mul_pow, show 2*(q+1)=2*q+2 by omega, pow_add β, pow_mul β 2 q]
      push_cast
      field_simp
      <;> ring

#print axioms factWeight_pos
#print axioms weight_ratio
#print axioms weightedL_bound
#print axioms normalized_secant
#print axioms observation_nonneg
#print axioms weightedY_bound
end
end Lanzarini.Originality05D
