import Originality05D_Stats
import Originality05D_Turns
import Originality05C_Jacobian
namespace Lanzarini.Originality05D
open Finset
open Originality05 Originality05C
noncomputable section

def pivotWeight (q : ℕ) : ℝ := 2*((2*q).choose q:ℝ)

theorem pivotWeight_pos (q : ℕ) : 0 < pivotWeight q := by
  have hh : 0 < (2*q).choose q := Nat.choose_pos (by omega)
  unfold pivotWeight
  positivity

theorem dyckCoeff_int {p M : ℕ} (w : Fin (2*p+1) → Fin M) :
    dyckCoeff p w = (((-1:ℤ)^p * signedSum (2*p) (intHeight w):ℤ):ℝ) := by
  unfold dyckCoeff signedSum intHeight
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [pow_add]
  ring

theorem dyckCoeff_bound {q M : ℕ} (w : Fin (2*(q+1)+1) → Fin M)
    (hw : w∈dyckSet (q+1) M) (j : Fin (q+1)) (hj : dyckExp (q+1) w j≠0) :
    |dyckCoeff (q+1) w| ≤ pivotWeight q*(2*((q+1)-1-j.val:ℕ)+1) := by
  obtain ⟨h0,hN,hu⟩ := (dyck_mem w).mp hw
  have hunit := dyck_int_unit w hw
  obtain ⟨t,ht,he⟩ := dyck_hit w j hj
  have htt : t<2*q+2 := by
    by_contra! h
    have hh : t=2*(q+1) := by omega
    rw [hh] at he
    simp [intHeight,hN] at he
    omega
  have hN' : intHeight w (2*q+2)=0 := by
    have hh : 2*q+2=2*(q+1) := by omega
    simp [hh,intHeight,hN]
  have hunit' : unitSteps (2*q+2) (intHeight w) := by
    simpa [show 2*q+2=2*(q+1) by omega] using hunit
  have hc := turn_count_reflect (intHeight w) q t (j.val+1)
    (by simp [intHeight,h0]) hN' htt (by simpa using he) hunit'
  have hb := signed_path_weight_turn_bound (2*q) (intHeight w) hunit'
  have hH : (0:ℤ) ≤ 2*((2*q).choose q:ℤ) := by positivity
  rw [show 2*q/2=q by omega] at hb
  have hB := hb.trans (mul_le_mul_of_nonneg_left (show
    (((range (2*q+1)).filter (fun r => secondDiff (intHeight w) r≠0)).card:ℤ) ≤ 2*(q+1-(j.val+1):ℕ)+1 by exact_mod_cast hc) hH)
  rw [dyckCoeff_int]
  have hn : |((-1:ℤ)^(q+1)*signedSum (2*(q+1)) (intHeight w))| =
      |signedSum (2*(q+1)) (intHeight w)| := by simp [abs_mul,abs_pow]
  rw [← Int.cast_abs,hn]
  unfold pivotWeight
  have hh : q+1-(j.val+1)=q+1-1-j.val := by omega
  rw [hh] at hB
  have hp : 2*(q+1)=2*q+2 := by omega
  rw [congrArg (fun n => signedSum n (intHeight w)) hp]
  exact_mod_cast hB

theorem dyckJacobian_bound (q M : ℕ) (x : Fin (q+1) → ℝ) (j : Fin (q+1))
    (A β : ℝ) (hβ : 0 < β) (hx : ∀ i, β^2≤x i ∧ x i≤A^2) :
    |pathJacobian (dyckSet (q+1) M) (dyckCoeff (q+1)) (dyckExp (q+1)) x j| /
      (pivotWeight q*(∏ i ∈ univ.filter (fun i : Fin (q+1) => i.val < q), x i)) ≤
      (((q+1)-j.val:ℕ):ℝ)*(2*((q+1)-1-j.val:ℕ)+1)*
        ((2*(q+1)).choose ((q+1)-1-j.val):ℝ)*(A/β)^(2*((q+1)-1-j.val)) := by
  exact pathJacobian_pivot_ratio _ _ _ x j A β (pivotWeight q) hβ (pivotWeight_pos q) hx
    (dyck_count_bound _ _ j) (fun w hw => dyck_degree w hw)
    (fun w hw hj i hi => dyck_prefix w hw j hj i hi)
    (fun w hw => dyck_multiplicity w hw j)
    (fun w hw hj => dyckCoeff_bound w hw j hj)

#print axioms pivotWeight_pos
#print axioms dyckCoeff_int
#print axioms dyckCoeff_bound
#print axioms dyckJacobian_bound
end
end Lanzarini.Originality05D
