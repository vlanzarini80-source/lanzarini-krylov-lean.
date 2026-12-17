import Originality05D_Final
namespace Lanzarini.Originality06
open Finset Set MeasureTheory intervalIntegral
open Originality05C Originality05D
noncomputable section

def baseChain (β : ℝ) : ℕ→ℝ := fun _ => β
def bumpChain (A β : ℝ) (m : ℕ) : ℕ→ℝ := fun n => if n=m+1 then A else β

theorem base_admissible (A β : ℝ) (hβ : 0<β) (hA : β≤A) :
    p878zl_admissible A β p878zk_flat (baseChain β) := by
  exact ⟨rfl,fun _ => by simp [p878zk_flat,show 0≤A by linarith],fun _ => ⟨le_rfl,hA⟩⟩

theorem bump_admissible (A β : ℝ) (hβ : 0<β) (hA : β≤A) (m : ℕ) :
    p878zl_admissible A β p878zk_flat (bumpChain A β m) := by
  refine ⟨rfl,fun _ => by simp [p878zk_flat,show 0≤A by linarith],?_⟩
  intro n
  by_cases hn : n=m+1 <;> simp [bumpChain,hn,hA]

theorem bump_gap (A β : ℝ) (m j : ℕ) :
    sqGap (bumpChain A β m) (baseChain β) j = if j=m then A^2-β^2 else 0 := by
  by_cases h : j=m <;> simp [sqGap,bumpChain,baseChain,h]

theorem bump_weightedX (A β : ℝ) (m j : ℕ) :
    weightedX (bumpChain A β m) (baseChain β) j =
      if j=m then factWeight m*(A^2-β^2) else 0 := by
  rw [weightedX,bump_gap]
  by_cases h : j=m <;> simp [h]

theorem bump_pivot_upper (A β : ℝ) (hβ : 0<β) (hA : β≤A) (m q : ℕ)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    physicalJ (bumpChain A β m) (baseChain β) q t (Fin.last q) ≤
      (A/β)^2*(pivotWeight q*(β^2)^q) := by
  let S := univ.filter (fun i : Fin (q+1) => i.val<q)
  let T := (A/β)^2
  have hT : 1≤T := by
    have hh : 1≤A/β := (le_div_iff₀ hβ).mpr (by simpa using hA)
    dsimp [T]
    nlinarith
  let f : Fin (q+1)→ℝ := fun i => if i.val=m then T else 1
  have hf (i : Fin (q+1)) : 0≤f i := by
    by_cases h : i.val=m <;> simp [f,h,show 0≤T by linarith]
  have hprod : ∏ i ∈ S, f i ≤ T := by
    by_cases hm : m<q
    · let j : Fin (q+1) := ⟨m,by omega⟩
      rw [prod_eq_single j]
      · simp [f,j]
      · intro i _ hi
        have h : i.val≠m := by intro hh; apply hi; exact Fin.ext hh
        simp [f,h]
      · intro hj
        exfalso
        apply hj
        simp [S,j,hm]
    · have he : ∏ i ∈ S, f i = 1 := by
        apply prod_eq_one
        intro i hi
        have hlt : i.val<q := (mem_filter.mp hi).2
        have h : i.val≠m := by omega
        simp [f,h]
      rw [he]
      exact hT
  have hcard : S.card=q := by
    have he : S=Finset.Iio (Fin.last q) := by
      ext i
      simp only [S,mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def,Fin.val_last]
    rw [he,Fin.card_Iio,Fin.val_last]
  have hcell (i : Fin (q+1)) :
      sqSegment (bumpChain A β m) (baseChain β) q t i≤β^2*f i := by
    by_cases hi : i.val=m
    · have h := (sqSegment_box A β hβ _ _ (bump_admissible A β hβ hA m)
          (base_admissible A β hβ hA) q t ht i).2
      have he : β^2*T=A^2 := by dsimp [T]; field_simp
      simpa [f,hi,he] using h
    · simp [sqSegment,bump_gap,baseChain,f,hi]
  unfold physicalJ
  rw [dyckJacobian_pivot q (cutSize q) (by unfold cutSize; omega)]
  change pivotWeight q*(∏ i ∈ S, sqSegment _ _ q t i)≤_
  have hprod' : (∏ i ∈ S, sqSegment (bumpChain A β m) (baseChain β) q t i)≤
      (β^2)^q*T := by
    calc
      _ ≤ ∏ i ∈ S, β^2*f i := prod_le_prod
        (fun i _ => (sq_nonneg β).trans ((sqSegment_box A β hβ _ _
          (bump_admissible A β hβ hA m) (base_admissible A β hβ hA) q t ht i).1))
        (fun i _ => hcell i)
      _ = (β^2)^q*(∏ i ∈ S,f i) := by rw [prod_mul_distrib,prod_const,hcard]
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hh := mul_le_mul_of_nonneg_left hprod' (pivotWeight_pos q).le
  calc
    _ ≤ pivotWeight q*((β^2)^q*T) := hh
    _ = _ := by dsimp [T]; ring

theorem bump_mean_pivot_upper (A β : ℝ) (hβ : 0<β) (hA : β≤A) (m q : ℕ) :
    meanJ (bumpChain A β m) (baseChain β) q (Fin.last q) ≤
      (A/β)^2*(pivotWeight q*(β^2)^q) := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ)≤1)
    ((physicalJ_continuous (bumpChain A β m) (baseChain β) q (Fin.last q)).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1)
    (bump_pivot_upper A β hβ hA m q)
  simpa [meanJ] using h

#print axioms base_admissible
#print axioms bump_admissible
#print axioms bump_gap
#print axioms bump_weightedX
#print axioms bump_pivot_upper
#print axioms bump_mean_pivot_upper
end
end Lanzarini.Originality06
