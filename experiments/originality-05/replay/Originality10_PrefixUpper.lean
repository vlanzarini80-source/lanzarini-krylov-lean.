import Originality10_Prefix
namespace Lanzarini.Originality10
open Finset Set MeasureTheory intervalIntegral Originality05C Originality05D
noncomputable section

theorem normalizedPivot_prefix_upper (A β : ℝ) (hβ : 0<β) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (n : ℕ) : normalizedPivot β b d n ≤ Real.exp (prefixExcess β b d n) := by
  let s := Finset.Iio (Fin.last n)
  let C := pivotWeight n*(β^2)^n
  have hC : 0<C := mul_pos (pivotWeight_pos _) (by positivity)
  have hbound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      physicalJ b d n t (Fin.last n) ≤ C*Real.exp (prefixExcess β b d n) := by
    let u : Fin (n+1)→ℝ := fun i => sqSegment b d n t i/β^2-1
    have hu : ∀ i ∈ s, 0≤u i := by
      intro i hi
      dsimp [u]
      have hh := (sqSegment_box A β hβ b d hb hd n t ht i).1
      exact sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by simpa using hh))
    have hsum : ∑ i ∈ s,u i ≤ prefixExcess β b d n := by
      unfold prefixExcess
      apply sum_le_sum
      intro i hi
      have hb0 := (hb.2.2 (i.val+1)).1
      have hd0 := (hd.2.2 (i.val+1)).1
      have hxb : 0≤b (i.val+1)^2/β^2-1 :=
        sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by simpa using pow_le_pow_left₀ hβ.le hb0 2))
      have hxd : 0≤d (i.val+1)^2/β^2-1 :=
        sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by simpa using pow_le_pow_left₀ hβ.le hd0 2))
      have he : u i=(1-t)*(d (i.val+1)^2/β^2-1)+t*(b (i.val+1)^2/β^2-1) := by
        dsimp [u,sqSegment,sqGap]; ring
      rw [he]
      nlinarith only [mul_nonneg ht.1 hxd,mul_nonneg (sub_nonneg.mpr ht.2) hxb]
    have hp : ∏ i ∈ s,(1+u i) ≤ Real.exp (prefixExcess β b d n) := by
      calc
        _ ≤ ∏ i ∈ s,Real.exp (u i) := prod_le_prod (fun i hi => by linarith [hu i hi]) (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (u i))
        _ = Real.exp (∑ i ∈ s,u i) := by rw [Real.exp_sum]
        _ ≤ _ := Real.exp_le_exp.mpr hsum
    have hprod : ∏ i ∈ s,(1+u i) = (∏ i ∈ s,sqSegment b d n t i)/(β^2)^n := by
      have hh : ∀ i : Fin (n+1), 1+u i=sqSegment b d n t i/β^2 := by intro i; dsimp [u]; ring
      simp_rw [hh]
      rw [Finset.prod_div_distrib]
      simp [s,Fin.card_Iio]
    rw [hprod] at hp
    have hp' := (div_le_iff₀ (show 0<(β^2)^n by positivity)).mp hp
    unfold physicalJ
    rw [dyckJacobian_pivot n (cutSize n) (by unfold cutSize; omega)]
    have he : (univ.filter (fun i : Fin (n+1) => i.val<n))=s := by
      ext i
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def,Fin.val_last]
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hp' (pivotWeight_pos n).le
    dsimp [C]
    nlinarith only [hh]
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ)≤1)
    ((physicalJ_continuous b d n (Fin.last n)).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) hbound
  have hi' : meanJ b d n (Fin.last n) ≤ C*Real.exp (prefixExcess β b d n) := by
    simpa [meanJ] using hi
  unfold normalizedPivot
  apply (div_le_iff₀ hC).mpr
  nlinarith only [hi']

#print axioms normalizedPivot_prefix_upper
end
end Lanzarini.Originality10
