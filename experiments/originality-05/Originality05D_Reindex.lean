import Originality05D_Split
import Originality05C_Closed
namespace Lanzarini.Originality05D
open Finset
noncomputable section

def wordAt {α : Type*} {n : ℕ} (w : Fin (n+1) → α) (r : ℕ) : α :=
  w ⟨min r n,by omega⟩

theorem wordAt_le {α : Type*} {n : ℕ} (w : Fin (n+1) → α) (r : ℕ) (hr : r≤n) :
    wordAt w r=w ⟨r,by omega⟩ := by simp [wordAt,min_eq_left hr]

theorem join_wordAt {M k l : ℕ} (a : Fin M × (Fin k → Fin M) × (Fin l → Fin M))
    (r : ℕ) (hr : r≤l+k) :
    wordAt (joinWord k l a) r =
      originality05C_join (p878y_pathVertices a.1 a.2.2)
        (p878y_pathVertices a.1 a.2.1) l k r := by
  rw [wordAt_le _ _ hr]
  by_cases h : r<l
  · simp [joinWord,originality05C_join,p878y_pathVertices,h,show r≤l by omega]
  · by_cases he : r=l
    · subst r
      simp [joinWord,originality05C_join,p878y_pathVertices]
    · have hh : ¬ r≤l := by omega
      have hk : l+k-r<k := by omega
      simp [joinWord,originality05C_join,p878y_pathVertices,h,he,hh,hk]

theorem join_word_endpoints {M k l : ℕ} (a : Fin M × (Fin k → Fin M) × (Fin l → Fin M)) :
    wordAt (joinWord k l a) 0 = p878y_pathVertices a.1 a.2.2 0 ∧
    wordAt (joinWord k l a) (l+k) = p878y_pathVertices a.1 a.2.1 0 := by
  constructor
  · rw [wordAt_le _ _ (by omega),join_start]
    rfl
  · rw [wordAt_le _ _ (by omega),join_end]
    rfl

theorem join_word_middle {M k l : ℕ} (a : Fin M × (Fin k → Fin M) × (Fin l → Fin M)) :
    wordAt (joinWord k l a) l = a.1 := by
  rw [wordAt_le _ _ (by omega),join_middle]

theorem join_word_product {M k l : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (a : Fin M × (Fin k → Fin M) × (Fin l → Fin M)) :
    p878y_walkMonomial A (wordAt (joinWord k l a)) (l+k) =
      p878y_walkMonomial A (originality05C_join (p878y_pathVertices a.1 a.2.2)
        (p878y_pathVertices a.1 a.2.1) l k) (l+k) := by
  unfold p878y_walkMonomial
  apply prod_congr rfl
  intro r hr
  rw [join_wordAt a (r+1) (by have := mem_range.mp hr; omega),
      join_wordAt a r (by have := mem_range.mp hr; omega)]

-- Exact reindexing at a split. The endpoint guard includes zero-length halves.
theorem split_sum {M k l : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (z : Fin M) :
    (∑ i : Fin M, (i.val:ℂ) * (∑ u : Fin k → Fin M, ∑ v : Fin l → Fin M,
      if p878y_pathVertices i u 0=z ∧ p878y_pathVertices i v 0=z then
        p878y_walkMonomial A (originality05C_join (p878y_pathVertices i v)
           (p878y_pathVertices i u) l k) (l+k) else 0)) =
    ∑ w : Fin (l+k+1) → Fin M, (wordAt w l).val * (
      if wordAt w 0=z ∧ wordAt w (l+k)=z then
        p878y_walkMonomial A (wordAt w) (l+k) else 0) := by
  let f : Fin M × (Fin k → Fin M) × (Fin l → Fin M) → ℂ := fun a =>
    (a.1.val:ℂ) * (if p878y_pathVertices a.1 a.2.1 0=z ∧ p878y_pathVertices a.1 a.2.2 0=z then
        p878y_walkMonomial A (originality05C_join (p878y_pathVertices a.1 a.2.2)
           (p878y_pathVertices a.1 a.2.1) l k) (l+k) else 0)
  have he : (∑ a, f a) = ∑ i : Fin M, ∑ u : Fin k → Fin M, ∑ v : Fin l → Fin M, f (i,u,v) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i hi
    exact Fintype.sum_prod_type (fun a : (Fin k → Fin M) × (Fin l → Fin M) => f (i,a))
  simp_rw [mul_sum]
  change (∑ i : Fin M, ∑ u : Fin k → Fin M, ∑ v : Fin l → Fin M, f (i,u,v)) = _
  rw [← he]
  apply Fintype.sum_equiv (splitEquiv (Fin M) k l)
  intro a
  dsimp only [f,splitEquiv,Equiv.coe_fn_mk]
  rw [join_word_middle, (join_word_endpoints a).1, (join_word_endpoints a).2,
    join_word_product]
  by_cases h : p878y_pathVertices a.1 a.2.1 0=z ∧ p878y_pathVertices a.1 a.2.2 0=z
  · simp [h,h.1,h.2]
  · have hh : ¬ (p878y_pathVertices a.1 a.2.2 0=z ∧ p878y_pathVertices a.1 a.2.1 0=z) := by tauto
    simp [h,hh]

theorem split_sum_fixed {M k l n : ℕ} (hn : l+k=n)
    (A : Matrix (Fin M) (Fin M) ℂ) (z : Fin M) :
    (∑ i : Fin M, (i.val:ℂ) * (∑ u : Fin k → Fin M, ∑ v : Fin l → Fin M,
      if p878y_pathVertices i u 0=z ∧ p878y_pathVertices i v 0=z then
        p878y_walkMonomial A (originality05C_join (p878y_pathVertices i v)
           (p878y_pathVertices i u) l k) (l+k) else 0)) =
    ∑ w : Fin (n+1) → Fin M, (wordAt w l).val * (
      if wordAt w 0=z ∧ wordAt w n=z then
        p878y_walkMonomial A (wordAt w) n else 0) := by
  subst n
  exact split_sum A z

#print axioms wordAt_le
#print axioms join_wordAt
#print axioms join_word_endpoints
#print axioms join_word_middle
#print axioms join_word_product
#print axioms split_sum
#print axioms split_sum_fixed
end
end Lanzarini.Originality05D
