import Originality05D_Dyck
import Originality05_ReflectionCount
import Originality05_FirstHitExist
import Originality05_Pivot
namespace Lanzarini.Originality05D
open Finset
open Originality05
noncomputable section

def intHeight {M n : ℕ} (w : Fin (n+1) → Fin M) (r : ℕ) : ℤ := height w r

theorem dyck_int_unit {p M : ℕ} (w : Fin (2*p+1) → Fin M) (hw : w∈dyckSet p M) :
    unitSteps (2*p) (intHeight w) := by
  intro r hr
  have hh := (dyck_mem w).mp hw |>.2.2 r hr
  unfold intHeight
  omega

theorem dyck_int_injective {p M : ℕ} :
    Function.Injective (intHeight : (Fin (2*p+1) → Fin M) → ℕ → ℤ) := by
  intro u v huv
  funext r
  have he := congrFun huv r.val
  unfold intHeight height at he
  rw [wordAt_le _ _ (by have := r.isLt; omega),wordAt_le _ _ (by have := r.isLt; omega)] at he
  have hr : (⟨r.val,by have := r.isLt; omega⟩ : Fin (2*p+1)) = r := Fin.ext rfl
  rw [hr] at he
  exact Fin.ext (by omega)

theorem dyck_degree {p M : ℕ} (w : Fin (2*p+1) → Fin M) (hw : w∈dyckSet p M) :
    ∑ j : Fin p, dyckExp p w j = p := by
  obtain ⟨h0,hN,hu⟩ := (dyck_mem w).mp hw
  change (∑ j : Fin p, upCount (height w) (2*p) j.val) = p
  rw [Fin.sum_univ_eq_sum_range]
  exact closed_degree (height w) p p hu (hN.trans h0.symm) (dyck_edge_bound (height w) p hu h0 hN)

theorem dyck_prefix {p M : ℕ} (w : Fin (2*p+1) → Fin M) (hw : w∈dyckSet p M)
    (j : Fin p) (hj : dyckExp p w j≠0) (i : Fin p) (hi : i≤j) :
    1 ≤ dyckExp p w i := by
  obtain ⟨h0,_,hu⟩ := (dyck_mem w).mp hw
  exact edge_hit_prefix (height w) (2*p) j.val i.val hu h0 hj hi

theorem dyck_multiplicity {p M : ℕ} (w : Fin (2*p+1) → Fin M) (hw : w∈dyckSet p M)
    (j : Fin p) : dyckExp p w j ≤ p-j.val := by
  by_cases h : dyckExp p w j=0
  · simp [h]
  · have hdeg := dyck_degree w hw
    let e := upCount (height w) (2*p)
    change (∑ i : Fin p, e i.val)=p at hdeg
    rw [Fin.sum_univ_eq_sum_range] at hdeg
    have hpre : j.val ≤ ∑ i ∈ range j.val, e i := by
      calc
        _ = ∑ _i ∈ range j.val, (1:ℕ) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          have hh := mem_range.mp hi
          exact dyck_prefix w hw j h ⟨i,by have := j.isLt; omega⟩ (by exact hh.le)
    have hsub : (∑ i ∈ range (j.val+1), e i) ≤ ∑ i ∈ range p, e i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by have := j.isLt; omega)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_range_succ,hdeg] at hsub
    change e j.val≤p-j.val
    omega

theorem dyck_hit {p M : ℕ} (w : Fin (2*p+1) → Fin M)
    (j : Fin p) (hj : dyckExp p w j≠0) :
    ∃ t ≤ 2*p, intHeight w t=(j.val:ℤ)+1 := by
  have he : ((range (2*p)).filter (fun r => height w r=j.val ∧ height w (r+1)=j.val+1)).Nonempty :=
    card_pos.mp (Nat.pos_of_ne_zero hj)
  obtain ⟨r,hr⟩ := he
  obtain ⟨hr,_,h⟩ := mem_filter.mp hr
  exact ⟨r+1,by have := mem_range.mp hr; omega,by unfold intHeight; omega⟩

theorem dyck_count_bound (p M : ℕ) (j : Fin p) :
    ((dyckSet p M).filter (fun w => dyckExp p w j≠0)).card ≤ (2*p).choose (p-1-j.val) := by
  classical
  let S := (dyckSet p M).filter (fun w => dyckExp p w j≠0)
  let T := S.image intHeight
  have hcard : T.card=S.card := card_image_of_injOn dyck_int_injective.injOn
  have hh (h : ℕ → ℤ) (hh : h∈T) :
      ∃ t < 2*p, firstHit h (j.val+1:ℕ) t := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hh
    obtain ⟨hw,hj⟩ := mem_filter.mp hw
    obtain ⟨h0,hN,hu⟩ := (dyck_mem w).mp hw
    obtain ⟨t,ht,he⟩ := dyck_hit w j hj
    have hs := dyck_int_unit w hw
    obtain ⟨r,hr,hf⟩ := firstHit_exists_bounded (intHeight w) t (j.val+1:ℕ)
      (by simp [intHeight,h0]; positivity) (by exact_mod_cast he.ge)
      (fun r hr => by have := hs r (by omega); omega)
    refine ⟨r,?_ ,hf⟩
    by_contra! h
    have heq : r=2*p := by omega
    have ht' := hf.1
    rw [heq] at ht'
    simp [intHeight,hN] at ht'
    omega
  let cut : (ℕ → ℤ) → ℕ := fun h => if H : h∈T then Classical.choose (hh h H) else 0
  have hbound := reflected_family_card_le_choose p (j.val+1) T cut (by
    intro h hm
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hm
    obtain ⟨hw,_⟩ := mem_filter.mp hw
    obtain ⟨h0,hN,hu⟩ := (dyck_mem w).mp hw
    have hcut := Classical.choose_spec (hh (intHeight w) hm)
    refine ⟨by simp [intHeight,h0],by simp [intHeight,hN],dyck_int_unit w hw,?_,?_,?_⟩
    · intro r hr
      have hh : min r (2*p)=2*p := min_eq_right (by omega)
      have he : wordAt w r = wordAt w (2*p) := by
        unfold wordAt
        congr 1
        apply Fin.ext
        simp [hh]
      unfold intHeight height
      rw [he]
      exact_mod_cast hN
    · simpa [cut,hm] using hcut.1
    · simpa [cut,hm] using hcut.2)
  rw [hcard,show p-(j.val+1)=p-1-j.val by omega] at hbound
  exact hbound

#print axioms dyck_int_unit
#print axioms dyck_int_injective
#print axioms dyck_degree
#print axioms dyck_prefix
#print axioms dyck_multiplicity
#print axioms dyck_hit
#print axioms dyck_count_bound
end
end Lanzarini.Originality05D
