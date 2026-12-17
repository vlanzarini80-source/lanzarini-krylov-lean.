import Originality05_ReflectionCount
import Originality05_WeightBound
import Mathlib
namespace Lanzarini.Originality05D
open Finset
open Originality05
noncomputable section

-- Every turn away from the reflection cut consumes one of the two adjoining
-- down steps in the reflected word.
theorem reflected_turn_local (h : ℕ → ℤ) (N t r : ℕ) (j : ℤ)
    (hu : unitSteps N h) (ht : h t=j) (hr : r+1<N)
    (hn : secondDiff h r≠0) :
    r+1=t ∨ reflectAfter h j t (r+1)<reflectAfter h j t r ∨
      reflectAfter h j t (r+2)<reflectAfter h j t (r+1) := by
  by_contra! hbad
  obtain ⟨hcut,hl,hright⟩ := hbad
  have he1 := hu r (by omega)
  have he2 := hu (r+1) hr
  rw [show r+1+1=r+2 by omega] at he2
  by_cases hb : r+1<t
  · have h1 := reflection_step_before (h:=h) (j:=j) (t:=t) (i:=r) (by omega)
    have h2 := reflection_step_before (h:=h) (j:=j) (t:=t) (i:=r+1) (by omega)
    rw [show r+1+1=r+2 by omega] at h2
    unfold secondDiff at hn
    omega
  · have h1 := reflection_step_after (h:=h) (j:=j) (t:=t) (i:=r) ht (by omega)
    have h2 := reflection_step_after (h:=h) (j:=j) (t:=t) (i:=r+1) ht (by omega)
    rw [show r+1+1=r+2 by omega] at h2
    unfold secondDiff at hn
    omega

theorem turn_count_reflect (h : ℕ → ℤ) (q t j : ℕ)
    (h0 : h 0=0) (hN : h (2*q+2)=0) (ht : t<2*q+2)
    (hh : h t=j) (hu : unitSteps (2*q+2) h) :
    ((range (2*q+1)).filter (fun r => secondDiff h r≠0)).card ≤ 2*(q+1-j)+1 := by
  let g := reflectAfter h (j:ℤ) t
  have hg := reflection_unitSteps hh hu
  have hgs : g 0=0 := by simp [g,reflectAfter,h0]
  have hge : g (2*q+2)=2*(j:ℤ) := reflection_endpoint hN ht
  have hd := downSet_displacement hg
  change g (2*q+2)-g 0 = ((2*q+2:ℕ):ℤ)-2*((downSet (2*q+2) g).card:ℤ) at hd
  rw [hgs,hge] at hd
  have hdc : (downSet (2*q+2) g).card=q+1-j := by omega
  let f : ℕ → ℕ := fun r => if g (r+1)<g r then 1 else 0
  have hf : (∑ r ∈ range (2*q+2), f r) = q+1-j := by
    rw [← Fin.sum_univ_eq_sum_range]
    change (∑ r : Fin (2*q+2), if g (r.val+1)<g r.val then (1:ℕ) else 0) = _
    rw [sum_boole]
    exact hdc
  have hl : (∑ r ∈ range (2*q+1), f r) ≤ q+1-j := by
    rw [← hf]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
  have hr : (∑ r ∈ range (2*q+1), f (r+1)) ≤ q+1-j := by
    rw [← hf,show 2*q+2=2*q+1+1 by omega, sum_range_succ' f (2*q+1)]
    omega
  have hc : (∑ r ∈ range (2*q+1), if r+1=t then (1:ℕ) else 0) ≤ 1 := by
    by_cases h : t=0
    · simp [h]
    · have hEq : (fun r : ℕ => if r+1=t then (1:ℕ) else 0) =
          fun r => if r=t-1 then 1 else 0 := by
        funext r
        split <;> split <;> omega
      rw [hEq]
      simp
      split <;> omega
  rw [card_filter]
  calc
    _ ≤ ∑ r ∈ range (2*q+1), ((if r+1=t then (1:ℕ) else 0)+f r+f (r+1)) := by
      apply sum_le_sum
      intro r hr
      split
      · rename_i hn
        have hlocal := reflected_turn_local h (2*q+2) t r (j:ℤ) hu hh (by have := mem_range.mp hr; omega) hn
        rcases hlocal with hlocal | hlocal | hlocal
        · simp [hlocal] <;> omega
        · simp [f,g,hlocal] <;> omega
        · simp [f,g,hlocal] <;> omega
      · omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib]
      omega

#print axioms reflected_turn_local
#print axioms turn_count_reflect
end
end Lanzarini.Originality05D
