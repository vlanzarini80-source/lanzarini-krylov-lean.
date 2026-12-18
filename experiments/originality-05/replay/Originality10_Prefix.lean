import Originality10_Factors
namespace Lanzarini.Originality10
open Finset Set MeasureTheory intervalIntegral Originality05C Originality05D
noncomputable section

theorem positive_prefix_product {ι : Type*} (s : Finset ι) (u : ι→ℝ) (hu : ∀ i ∈ s, 0≤u i) :
    1+∑ i ∈ s,u i ≤ ∏ i ∈ s,(1+u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have hua := hu a (Finset.mem_insert_self _ _)
    have hus : ∀ i ∈ s, 0≤u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hs : 0≤∑ i ∈ s,u i := sum_nonneg hus
    have h := mul_le_mul_of_nonneg_left (ih hus) (show 0≤1+u a by linarith)
    nlinarith only [h, mul_nonneg hua hs]

-- Prefix excess in dimensionless squares, excluding the active bond.
def prefixExcess (β : ℝ) (b d : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Iio (Fin.last n), ((b (i.val+1)^2/β^2-1)+(d (i.val+1)^2/β^2-1))

theorem normalizedPivot_prefix_lower (A β : ℝ) (hβ : 0<β) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (n : ℕ) : 1+prefixExcess β b d n/2 ≤ normalizedPivot β b d n := by
  let s := Finset.Iio (Fin.last n)
  let B : ℝ := ∑ i ∈ s, (b (i.val+1)^2/β^2-1)
  let D : ℝ := ∑ i ∈ s, (d (i.val+1)^2/β^2-1)
  let C := pivotWeight n*(β^2)^n
  have hC : 0<C := mul_pos (pivotWeight_pos _) (by positivity)
  have hbound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      C*(1+D+t*(B-D)) ≤ physicalJ b d n t (Fin.last n) := by
    let u : Fin (n+1)→ℝ := fun i => sqSegment b d n t i/β^2-1
    have hu : ∀ i ∈ s, 0≤u i := by
      intro i hi
      dsimp [u]
      have hh := (sqSegment_box A β hβ b d hb hd n t ht i).1
      exact sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by simpa using hh))
    have hp := positive_prefix_product s u hu
    have hsum : ∑ i ∈ s,u i = D+t*(B-D) := by
      dsimp [u,B,D]
      rw [←sum_sub_distrib,Finset.mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      unfold sqSegment sqGap
      ring
    rw [hsum] at hp
    have hprod : ∏ i ∈ s,(1+u i) = (∏ i ∈ s,sqSegment b d n t i)/(β^2)^n := by
      have hh : ∀ i : Fin (n+1), 1+u i=sqSegment b d n t i/β^2 := by intro i; dsimp [u]; ring
      simp_rw [hh]
      rw [Finset.prod_div_distrib]
      simp [s,Fin.card_Iio]
    rw [hprod] at hp
    have hp' := (le_div_iff₀ (show 0<(β^2)^n by positivity)).mp hp
    unfold physicalJ
    rw [dyckJacobian_pivot n (cutSize n) (by unfold cutSize; omega)]
    have he : (univ.filter (fun i : Fin (n+1) => i.val<n))=s := by
      ext i
      simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def,Fin.val_last]
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hp' (pivotWeight_pos n).le
    dsimp [C]
    nlinarith only [hh]
  have hcont : Continuous (fun t : ℝ => C*(1+D+t*(B-D))) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ)≤1)
    (hcont.intervalIntegrable 0 1) ((physicalJ_continuous b d n (Fin.last n)).intervalIntegrable 0 1) hbound
  have hEval : (∫ t in (0:ℝ)..1, C*(1+D+t*(B-D))) = C*(1+D+(B-D)/2) := by
    have hc : IntervalIntegrable (fun _ : ℝ => 1+D) volume 0 1 := continuous_const.intervalIntegrable 0 1
    have hl : IntervalIntegrable (fun x : ℝ => x*(B-D)) volume 0 1 := (continuous_id.mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hc hl,intervalIntegral.integral_mul_const]
    simp [integral_id] <;> ring_nf <;> simp
  rw [hEval] at hi
  change _ ≤ meanJ b d n (Fin.last n) at hi
  have he : prefixExcess β b d n = B+D := by unfold prefixExcess; dsimp [B,D]; rw [sum_add_distrib]
  unfold normalizedPivot
  rw [he]
  apply (le_div_iff₀ hC).mpr
  change (1+(B+D)/2)*C ≤ _
  nlinarith only [hi]

#print axioms positive_prefix_product
#print axioms normalizedPivot_prefix_lower
end
end Lanzarini.Originality10
