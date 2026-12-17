import Originality05D_Coeff
namespace Lanzarini.Originality05D
open Finset
open Originality05 Originality05C
noncomputable section

def mountWord (p M : ℕ) (hM : p<M) (r : Fin (2*p+1)) : Fin M :=
  ⟨min r.val (2*p-r.val),by
    by_cases h : r.val≤p
    · exact lt_of_le_of_lt (min_le_left _ _ |>.trans h) hM
    · exact lt_of_le_of_lt (min_le_right _ _ |>.trans (by omega)) hM⟩

theorem mount_height (p M : ℕ) (hM : p<M) (r : ℕ) (hr : r≤2*p) :
    height (mountWord p M hM) r=min r (2*p-r) := by
  unfold height
  rw [wordAt_le _ _ hr]
  rfl

theorem mount_mem (p M : ℕ) (hM : p<M) : mountWord p M hM∈dyckSet p M := by
  apply (dyck_mem _).mpr
  refine ⟨by rw [mount_height _ _ _ _ (by omega)];simp,
    by rw [mount_height _ _ _ _ (by omega)];simp,?_⟩
  intro r hr
  rw [mount_height _ _ _ _ (by omega),mount_height _ _ _ _ (by omega)]
  by_cases hh : r<p
  · rw [min_eq_left (by omega : r+1≤2*p-(r+1)),min_eq_left (by omega : r≤2*p-r)]
    exact Or.inl rfl
  · rw [min_eq_right (by omega : 2*p-(r+1)≤r+1),min_eq_right (by omega : 2*p-r≤r)]
    right
    omega

theorem mount_last_nonzero (q M : ℕ) (hM : q+1<M) :
    dyckExp (q+1) (mountWord (q+1) M hM) (Fin.last q)≠0 := by
  apply Nat.ne_of_gt
  unfold dyckExp upCount
  apply card_pos.mpr
  refine ⟨q,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
  change height (mountWord (q+1) M hM) q=q ∧ height (mountWord (q+1) M hM) (q+1)=q+1
  rw [mount_height _ _ _ _ (by omega),mount_height _ _ _ _ (by omega)]
  constructor <;> apply min_eq_left <;> omega

theorem mount_exponents (q M : ℕ) (hM : q+1<M) (i : Fin (q+1)) :
    dyckExp (q+1) (mountWord (q+1) M hM) i=1 := by
  let w := mountWord (q+1) M hM
  have hw := mount_mem (q+1) M hM
  have hpos (j : Fin (q+1)) : 1≤dyckExp (q+1) w j :=
    dyck_prefix w hw (Fin.last q) (mount_last_nonzero q M hM) j (Fin.le_last j)
  have he : (∑ j : Fin (q+1), (1:ℕ)) = ∑ j : Fin (q+1), dyckExp (q+1) w j := by
    rw [dyck_degree w hw]
    simp
  exact ((sum_eq_sum_iff_of_le (fun j _ => hpos j)).mp he i (mem_univ i)).symm

theorem mount_signed (q M : ℕ) (hM : q+1<M) :
    dyckCoeff (q+1) (mountWord (q+1) M hM)=pivotWeight q := by
  let w := mountWord (q+1) M hM
  have he : signedSum (2*(q+1)) (intHeight w) = signedSum (2*(q+1)) (mountain (q+1)) := by
    unfold signedSum
    apply sum_congr rfl
    intro r hr
    have hh : r≤2*(q+1) := by have := mem_range.mp hr; omega
    have h : intHeight w r=mountain (q+1) r := by
      unfold intHeight w
      rw [mount_height _ _ _ _ hh]
      by_cases h : r≤q+1
      · rw [mountain_ascent h,min_eq_left (by omega : r≤2*(q+1)-r)]
      · rw [mountain_descent (by omega : q+1≤r),min_eq_right (by omega : 2*(q+1)-r≤r)]
        omega
    rw [h]
  rw [dyckCoeff_int,he]
  have h := mountain_signed_pivot q
  have hp : 2*(q+1)=2*q+2 := by omega
  rw [hp]
  unfold pivotWeight
  exact_mod_cast h

theorem last_support_singleton (q M : ℕ) (hM : q+1<M) :
    (dyckSet (q+1) M).filter (fun w => dyckExp (q+1) w (Fin.last q)≠0) =
      {mountWord (q+1) M hM} := by
  classical
  let S := (dyckSet (q+1) M).filter (fun w => dyckExp (q+1) w (Fin.last q)≠0)
  have hcard : S.card ≤ 1 := by
    have hc := dyck_count_bound (q+1) M (Fin.last q)
    simpa [S] using hc
  have hmem : mountWord (q+1) M hM∈S := mem_filter.mpr ⟨mount_mem _ _ hM,mount_last_nonzero _ _ hM⟩
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨hmem,?_⟩
  intro w hw
  exact card_le_one.mp hcard w hw _ hmem

theorem dyckJacobian_pivot (q M : ℕ) (hM : q+1<M) (x : Fin (q+1) → ℝ) :
    pathJacobian (dyckSet (q+1) M) (dyckCoeff (q+1)) (dyckExp (q+1)) x (Fin.last q) =
      pivotWeight q*(∏ i ∈ univ.filter (fun i : Fin (q+1) => i.val<q), x i) := by
  classical
  let j := Fin.last q
  let S := (dyckSet (q+1) M).filter (fun w => dyckExp (q+1) w j≠0)
  unfold pathJacobian
  have he : (∑ w ∈ S, dyckCoeff (q+1) w * monomialPartial (dyckExp (q+1) w) x j) =
      ∑ w ∈ dyckSet (q+1) M, dyckCoeff (q+1) w * monomialPartial (dyckExp (q+1) w) x j := by
    apply sum_subset (filter_subset _ _)
    intro w hw hn
    have hzero : dyckExp (q+1) w j=0 := by simpa [S,hw] using hn
    rw [partial_zero_of_exponent_zero _ _ _ hzero,mul_zero]
  rw [← he]
  change (∑ w ∈ S, dyckCoeff (q+1) w * monomialPartial (dyckExp (q+1) w) x j) = _
  have hs : S={mountWord (q+1) M hM} := last_support_singleton q M hM
  rw [hs,sum_singleton,mount_signed]
  congr 1
  unfold monomialPartial
  simp only [mount_exponents, Nat.cast_one, Nat.sub_self,pow_zero,mul_one,one_mul,pow_one]
  congr 1
  ext i
  simp [j,Fin.ext_iff]
  have := i.isLt
  omega

#print axioms mount_height
#print axioms mount_mem
#print axioms mount_last_nonzero
#print axioms mount_exponents
#print axioms mount_signed
#print axioms last_support_singleton
#print axioms dyckJacobian_pivot
end
end Lanzarini.Originality05D
