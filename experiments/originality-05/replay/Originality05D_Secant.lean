import Originality05D_Pivot
import Originality05C_Closure
namespace Lanzarini.Originality05D
open Finset Set MeasureTheory intervalIntegral
open Originality05C
noncomputable section

def sqGap (b d : ℕ → ℝ) (j : ℕ) : ℝ := b (j+1)^2-d (j+1)^2

def sqSegment (b d : ℕ → ℝ) (q : ℕ) (t : ℝ) (j : Fin (q+1)) : ℝ :=
  d (j.val+1)^2+t*sqGap b d j.val

def cutSize (q : ℕ) : ℕ := 2*(q+1)+2

def physicalJ (b d : ℕ → ℝ) (q : ℕ) (t : ℝ) (j : Fin (q+1)) : ℝ :=
  pathJacobian (dyckSet (q+1) (cutSize q)) (dyckCoeff (q+1)) (dyckExp (q+1)) (sqSegment b d q t) j

def meanJ (b d : ℕ → ℝ) (q : ℕ) (j : Fin (q+1)) : ℝ :=
  ∫ t in (0:ℝ)..1, physicalJ b d q t j

def rawGap (b d : ℕ → ℝ) (q : ℕ) : ℝ :=
  iteratedDeriv (2*(q+1)) (p878ze_K p878zk_flat b) 0 -
  iteratedDeriv (2*(q+1)) (p878ze_K p878zk_flat d) 0

def jacBound (A β : ℝ) (q : ℕ) (j : Fin (q+1)) : ℝ :=
  (((q+1)-j.val:ℕ):ℝ)*(2*((q+1)-1-j.val:ℕ)+1)*
        ((2*(q+1)).choose ((q+1)-1-j.val):ℝ)*(A/β)^(2*((q+1)-1-j.val))

theorem sqSegment_box (A β : ℝ) (hβ : 0<β) (b d : ℕ → ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (q : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (j : Fin (q+1)) :
    β^2≤sqSegment b d q t j ∧ sqSegment b d q t j≤A^2 := by
  obtain ⟨hb1,hb2⟩ := hb.2.2 (j.val+1)
  obtain ⟨hd1,hd2⟩ := hd.2.2 (j.val+1)
  have hb0 : 0≤b (j.val+1) := by linarith
  have hd0 : 0≤d (j.val+1) := by linarith
  have hA : 0≤A := by linarith
  have h1 := pow_le_pow_left₀ hβ.le hb1 2
  have h2 := pow_le_pow_left₀ hβ.le hd1 2
  have h3 := pow_le_pow_left₀ hb0 hb2 2
  have h4 := pow_le_pow_left₀ hd0 hd2 2
  rw [sqSegment,sqGap]
  have h0 := ht.1
  have h5 := ht.2
  constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1),mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h2)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h3),mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h4)]

theorem physicalJ_continuous (b d : ℕ → ℝ) (q : ℕ) (j : Fin (q+1)) :
    Continuous (fun t => physicalJ b d q t j) :=
  pathJacobian_continuous _ _ _ (fun i => d (i.val+1)^2) (fun i => sqGap b d i.val) j

theorem physical_secant (A β : ℝ) (hβ : 0<β) (b d : ℕ → ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (q : ℕ) :
    rawGap b d q = ∑ j : Fin (q+1), meanJ b d q j * sqGap b d j.val := by
  let z : Fin (cutSize q) := ⟨0,by unfold cutSize; omega⟩
  have hM : 2*(q+1)+1<cutSize q := by unfold cutSize; omega
  unfold rawGap
  rw [physical_dyck_polynomial A β hβ b hb (q+1) (cutSize q) z rfl hM,
      physical_dyck_polynomial A β hβ d hd (q+1) (cutSize q) z rfl hM]
  have he := polynomial_secant (dyckSet (q+1) (cutSize q)) (dyckCoeff (q+1)) (dyckExp (q+1))
    (fun i => d (i.val+1)^2) (fun i => sqGap b d i.val)
  have hh : (fun i : Fin (q+1) => d (i.val+1)^2+sqGap b d i.val) =
      fun i => b (i.val+1)^2 := by funext i; unfold sqGap; ring
  rw [hh] at he
  exact he

theorem physical_pivot_lower (A β : ℝ) (hβ : 0<β) (b d : ℕ → ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (q : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    pivotWeight q*(β^2)^q ≤ physicalJ b d q t (Fin.last q) := by
  unfold physicalJ
  rw [dyckJacobian_pivot q (cutSize q) (by unfold cutSize; omega)]
  have he : (univ.filter (fun i : Fin (q+1) => i.val<q))=Finset.Iio (Fin.last q) := by
    ext i
    simp only [mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def,Fin.val_last]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (pivotWeight_pos q).le
  calc
    _ = ∏ _i ∈ Finset.Iio (Fin.last q), β^2 := by simp [Fin.card_Iio]
    _ ≤ _ := prod_le_prod (fun _ _ => sq_nonneg β) (fun i _ => (sqSegment_box A β hβ b d hb hd q t ht i).1)

theorem mean_pivot_lower (A β : ℝ) (hβ : 0<β) (b d : ℕ → ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (q : ℕ) :
    pivotWeight q*(β^2)^q ≤ meanJ b d q (Fin.last q) := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ)≤1)
    (continuous_const.intervalIntegrable 0 1) ((physicalJ_continuous b d q (Fin.last q)).intervalIntegrable 0 1)
    (physical_pivot_lower A β hβ b d hb hd q)
  simpa [meanJ] using h

theorem mean_pivot_pos (A β : ℝ) (hβ : 0<β) (b d : ℕ → ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (q : ℕ) : 0 < meanJ b d q (Fin.last q) :=
  lt_of_lt_of_le (mul_pos (pivotWeight_pos q) (by positivity)) (mean_pivot_lower A β hβ b d hb hd q)

theorem meanJacobian_ratio (A β : ℝ) (hβ : 0<β) (b d : ℕ → ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (q : ℕ) (j : Fin (q+1)) :
    |meanJ b d q j/meanJ b d q (Fin.last q)|≤jacBound A β q j := by
  apply integrated_ratio_bound (fun t => physicalJ b d q t j)
    (fun t => physicalJ b d q t (Fin.last q)) (pivotWeight q*(β^2)^q)
    (jacBound A β q j) (mul_pos (pivotWeight_pos q) (by positivity))
    (physicalJ_continuous _ _ _ _) (physicalJ_continuous _ _ _ _)
    (physical_pivot_lower A β hβ b d hb hd q)
  intro t ht
  have hp := physical_pivot_lower A β hβ b d hb hd q t ht
  have hpos : 0<physicalJ b d q t (Fin.last q) := lt_of_lt_of_le (mul_pos (pivotWeight_pos q) (by positivity)) hp
  apply (div_le_iff₀ hpos).mp
  unfold physicalJ
  rw [dyckJacobian_pivot q (cutSize q) (by unfold cutSize; omega)]
  exact dyckJacobian_bound q (cutSize q) (sqSegment b d q t) j A β hβ
    (sqSegment_box A β hβ b d hb hd q t ht)

#print axioms sqSegment_box
#print axioms physicalJ_continuous
#print axioms physical_secant
#print axioms physical_pivot_lower
#print axioms mean_pivot_lower
#print axioms mean_pivot_pos
#print axioms meanJacobian_ratio
end
end Lanzarini.Originality05D
