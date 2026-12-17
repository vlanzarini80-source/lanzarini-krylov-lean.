import P87_8zs_WeightedWord
namespace Lanzarini
noncomputable section
open scoped BigOperators

def p878zs_weightedPower {N : ℕ} (a : Fin N → ℝ) (k l : ℕ)
    (W : Fin N → ℂ) (z : Fin N) : ℂ :=
  ∑ i : Fin N, W i * ((p878zr_jacobi a (fun _ => 1)^l) z i *
     (p878zr_jacobi a (fun _ => 1)^k) i z)

theorem p878zs_weighted_expand {N : ℕ} (a : Fin N → ℝ) (k l : ℕ)
    (W : Fin N → ℂ) (z : Fin N) :
    p878zs_weightedPower a k l W z =
      ∑ p ∈ (p878zs_words k) ×ˢ (p878zs_words l), p878zs_weightedWord a p.1 p.2 W z := by
  unfold p878zs_weightedPower p878zs_weightedWord
  rw [p878zs_power_words,p878zs_power_words,Finset.sum_product]
  simp only [Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]

theorem p878zs_weighted_bound {N : ℕ} (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (m k l : ℕ)
    (W : Fin N → ℂ) (z : Fin N) (hz : z.val=0) (B : ℝ)
    (hB : 0 ≤ B) (hW : ∀ i, ‖W i‖ ≤ B) :
    ‖p878zs_weightedPower (fun i : Fin N => if i.val=m then t else 0) k l W z -
      p878zs_weightedPower (fun _ : Fin N => 0) k l W z‖ ≤
      B*((k+l).choose (2*m+1):ℝ)*3^(k+l-(2*m+1)) := by
  let a : Fin N → ℝ := fun i => if i.val=m then t else 0
  let c : Fin N → ℝ := fun _ => 0
  let E := (p878zs_words k) ×ˢ (p878zs_words l)
  let f : List (Fin 3) × List (Fin 3) → ℂ := fun p =>
    p878zs_weightedWord a p.1 p.2 W z - p878zs_weightedWord c p.1 p.2 W z
  let S := E.filter fun p => f p ≠ 0
  let T := S.image fun p => p.1++p.2
  have hc : S.card ≤ (k+l).choose (2*m+1)*3^(k+l-(2*m+1)) := by
    have hc1 : T.card=S.card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq he
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hq' := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have hlen : p.1.length=q.1.length := (p878zs_words_length k p.1 hp'.1).trans (p878zs_words_length k q.1 hq'.1).symm
      obtain ⟨h1,h2⟩ := List.append_inj he hlen
      exact Prod.ext h1 h2
    rw [←hc1]
    apply p878zr_mandatory_count
    intro w hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    refine ⟨by simp [p878zs_words_length k p.1 hp'.1,p878zs_words_length l p.2 hp'.2],?_⟩
    exact p878zs_weighted_marked t m p.1 p.2 W z hz (sub_ne_zero.mp (Finset.mem_filter.mp hp).2)
  have ha (i : Fin N) : |a i| ≤ 1 := by by_cases hi : i.val=m <;> simp [a,hi,abs_of_nonneg ht,ht1]
  have hcc (i : Fin N) : |c i| ≤ 1 := by simp [c]
  change ‖p878zs_weightedPower a k l W z - p878zs_weightedPower c k l W z‖ ≤ _
  rw [p878zs_weighted_expand,p878zs_weighted_expand,←Finset.sum_sub_distrib]
  change ‖∑ p ∈ E, f p‖ ≤ _
  have he : ∑ p ∈ E, f p = ∑ p ∈ S, f p := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnp
    by_contra hn
    exact hnp (Finset.mem_filter.mpr ⟨hp,hn⟩)
  rw [he]
  calc
    _ ≤ ∑ p ∈ S, ‖f p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, B := by
      apply Finset.sum_le_sum
      intro p hp
      have hmark := p878zs_weighted_marked t m p.1 p.2 W z hz (sub_ne_zero.mp (Finset.mem_filter.mp hp).2)
      obtain ⟨x,y,hxy,_,_⟩ := hmark
      have hstat : (2:Fin 3) ∈ p.1++p.2 := by rw [hxy]; simp
      have hz0 : p878zs_weightedWord c p.1 p.2 W z=0 := by
        rcases List.mem_append.mp hstat with hu|hv
        · simp [c,p878zs_weightedWord,p878zs_flat_stationary_zero p.1 hu]
        · simp [c,p878zs_weightedWord,p878zs_flat_stationary_zero p.2 hv]
      dsimp [f]
      rw [hz0,sub_zero]
      exact p878zs_weighted_norm a ha p.1 p.2 W z B hB hW
    _ = (S.card:ℝ)*B := by simp
    _ ≤ _ := by
      have hh : (S.card:ℝ) ≤ ((k+l).choose (2*m+1):ℝ)*3^(k+l-(2*m+1)) := by exact_mod_cast hc
      calc
        _ ≤ _ * B := mul_le_mul_of_nonneg_right hh hB
        _ = _ := by ring

end
end Lanzarini
