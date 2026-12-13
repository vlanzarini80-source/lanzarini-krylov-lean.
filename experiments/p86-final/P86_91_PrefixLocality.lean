import P86_Theorem91
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

-- Compare sums on two different finite index sets, with a zero tail.
theorem p86_91_prefix_sum {N M : ℕ} (hMN : M ≤ N)
    (F : Fin N → ℂ) (G : Fin M → ℂ)
    (hF : ∀ i, M ≤ i.val → F i = 0)
    (hG : ∀ i : Fin M, F ⟨i.val, by omega⟩ = G i) :
    (∑ i : Fin N, F i) = ∑ i : Fin M, G i := by
  classical
  let S := Finset.univ.filter (fun i : Fin N => i.val < M)
  have hs : (∑ i ∈ S, F i) = ∑ i : Fin N, F i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    apply hF i
    have hh : ¬ i.val < M := by
      intro hh
      exact hn (Finset.mem_filter.mpr ⟨hi,hh⟩)
    omega
  rw [← hs]
  apply Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin M))
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj e
    exact Fin.ext (congrArg (fun x : Fin M => x.val) e)
  · intro j hj
    refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩, ?_⟩
    exact Fin.ext rfl
  · intro i hi
    have h := hG ⟨i.val, (Finset.mem_filter.mp hi).2⟩
    exact h

-- A walk from the origin to site i that exits the first M sites
-- must have at least 2*M-i steps. This compares different dimensions.
theorem p86_91_prefix_power {N M : ℕ} (hMN : M ≤ N)
    (A : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin M) (Fin M) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hB : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → B i j = 0)
    (hAB : ∀ i j : Fin M, A ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ = B i j)
    (z : Fin N) (w : Fin M) (hz : z.val = 0) (hw : w.val = 0)
    (k : ℕ) (i : Fin M) (hk : k+i.val < 2*M) :
    (A^k) ⟨i.val,by omega⟩ z = (B^k) i w := by
  induction k generalizing i with
  | zero =>
    have he : (⟨i.val, by omega⟩ : Fin N) = z ↔ i = w := by
      constructor
      · intro h
        apply Fin.ext
        have h' := congrArg Fin.val h
        change i.val = z.val at h'
        omega
      · intro h
        apply Fin.ext
        change i.val = z.val
        rw [h,hw,hz]
    simp [Matrix.one_apply, he]
  | succ k ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    apply p86_91_prefix_sum hMN
    · intro l hl
      by_cases hband : i.val > l.val+1 ∨ l.val > i.val+1
      · rw [hA _ _ hband, zero_mul]
      · have hk' : l.val > z.val+k := by omega
        rw [p86_2_power_band A hA k l z (Or.inl hk'),mul_zero]
    · intro l
      rw [hAB i l]
      by_cases hband : i.val > l.val+1 ∨ l.val > i.val+1
      · rw [hB i l hband,zero_mul,zero_mul]
      · rw [ih l (by omega)]

-- Apply walk locality to actual physical jets, not an independent model.
theorem p86_91_prefix_state {N M : ℕ} (hMN : M ≤ N)
    (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (ha : ∀ i : Fin M, a ⟨i.val,by omega⟩ = c i)
    (hb : ∀ i : Fin M, i.val+1 < M → b ⟨i.val,by omega⟩ = d i)
    (z : Fin N) (w : Fin M) (hz : z.val = 0) (hw : w.val = 0)
    (k : ℕ) (i : Fin M) (hk : k+i.val < 2*M) :
    p86_WZ N a b z ⟨i.val,by omega⟩ k 0 =
      p86_WZ M c d w i k 0 := by
  rw [p86_WZ_entry,p86_WZ_entry]
  apply p86_91_prefix_power hMN _ _ (p86_2_band_entry N a b)
    (p86_2_band_entry M c d) _ z w hz hw k i hk
  intro u v
  by_cases he : u = v
  · subst v
    simp [p86_D_gen,jacobiComplex,jacobiReal,jacobiRealEntry,ha]
  · have hn : (⟨u.val,by omega⟩ : Fin N) ≠ ⟨v.val,by omega⟩ := by
      intro h
      exact he (Fin.ext (congrArg (fun x : Fin N => x.val) h))
    by_cases h1 : u.val+1 = v.val
    · have h2 : v.val+1 ≠ u.val := by omega
      simp [p86_D_gen,jacobiComplex,jacobiReal,jacobiRealEntry,he,hn,h1,h2,hb u (by omega)]
    · by_cases h2 : v.val+1 = u.val
      · simp [p86_D_gen,jacobiComplex,jacobiReal,jacobiRealEntry,he,hn,h1,h2,hb v (by omega)]
      · simp [p86_D_gen,jacobiComplex,jacobiReal,jacobiRealEntry,he,hn,h1,h2]

-- The full probability jet only sees products whose two walk lengths
-- sum to the derivative order. Hence the same threshold applies.
theorem p86_91_prefix_probability {N M : ℕ} (hMN : M ≤ N)
    (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (ha : ∀ i : Fin M, a ⟨i.val,by omega⟩ = c i)
    (hb : ∀ i : Fin M, i.val+1 < M → b ⟨i.val,by omega⟩ = d i)
    (z : Fin N) (w : Fin M) (hz : z.val = 0) (hw : w.val = 0)
    (k : ℕ) (i : Fin M) (hk : k < 2*M) :
    p85_2_probabilityJet N a b (p86_G_e0 z) ⟨i.val,by omega⟩ k 0 =
      p85_2_probabilityJet M c d (p86_G_e0 w) i k 0 := by
  unfold p85_2_probabilityJet
  apply congrArg Complex.re
  apply p86_W_pair_agree _ _ _ _ i.val i.val k 0 0
  · intro l hl
    exact p86_WZ_support N a b z ⟨i.val,by omega⟩ hz l hl
  · exact p86_WZ_support M c d w i hw
  · intro l hl
    exact p86_WZ_support N a b z ⟨i.val,by omega⟩ hz l hl
  · exact p86_WZ_support M c d w i hw
  · intro l h1 h2 h3
    exact p86_91_prefix_state hMN a b c d ha hb z w hz hw l i (by omega)
  · intro l h1 h2 h3
    exact p86_91_prefix_state hMN a b c d ha hb z w hz hw l i (by omega)

theorem p86_91_probability_tail (N : ℕ) (a b : Fin N → ℝ)
    (z i : Fin N) (hz : z.val = 0) (k : ℕ) (hk : k < 2*i.val) :
    p85_2_probabilityJet N a b (p86_G_e0 z) i k 0 = 0 := by
  have h : p85_2_pairJet (p86_WZ N a b z i) (p86_WZ N a b z i) k 0 0 0 =
      p85_2_pairJet (fun _ _ => (0:ℂ)) (fun _ _ => (0:ℂ)) k 0 0 0 := by
    apply p86_W_pair_agree _ _ _ _ i.val i.val k 0 0
    · exact p86_WZ_support N a b z i hz
    · intros; rfl
    · exact p86_WZ_support N a b z i hz
    · intros; rfl
    · intro l h1 h2 h3; omega
    · intro l h1 h2 h3; omega
  have hzero (l u v : ℕ) :
      p85_2_pairJet (fun _ _ => (0:ℂ)) (fun _ _ => (0:ℂ)) l u v 0 = 0 := by
    induction l generalizing u v with
    | zero => simp [p85_2_pairJet]
    | succ l ih => simp [p85_2_pairJet,ih]
  change (p85_2_pairJet (p86_WZ N a b z i) (p86_WZ N a b z i) k 0 0 0).re = 0
  rw [h,hzero,Complex.zero_re]

-- Any weighted moment with matching prefix weights is local to order 2*M-1.
theorem p86_91_prefix_moment {N M : ℕ} (hMN : M ≤ N)
    (a b : Fin N → ℝ) (c d : Fin M → ℝ)
    (ha : ∀ i : Fin M, a ⟨i.val,by omega⟩ = c i)
    (hb : ∀ i : Fin M, i.val+1 < M → b ⟨i.val,by omega⟩ = d i)
    (z : Fin N) (w : Fin M) (hz : z.val = 0) (hw : w.val = 0)
    (u : Fin N → ℝ) (v : Fin M → ℝ)
    (hu : ∀ i : Fin M, u ⟨i.val,by omega⟩ = v i)
    (k : ℕ) (hk : k < 2*M) :
    p85_2_momentJet N a b (p86_G_e0 z) u k 0 =
      p85_2_momentJet M c d (p86_G_e0 w) v k 0 := by
  unfold p85_2_momentJet
  have h := p86_91_prefix_sum hMN
    (fun i => ((u i * p85_2_probabilityJet N a b (p86_G_e0 z) i k 0 : ℝ) : ℂ))
    (fun i => ((v i * p85_2_probabilityJet M c d (p86_G_e0 w) i k 0 : ℝ) : ℂ))
    (by
      intro i hi
      change ((u i * p85_2_probabilityJet N a b (p86_G_e0 z) i k 0 : ℝ) : ℂ) = 0
      rw [p86_91_probability_tail N a b z i hz k (by omega),mul_zero,Complex.ofReal_zero])
    (by
      intro i
      change ((u ⟨i.val,by omega⟩ * p85_2_probabilityJet N a b (p86_G_e0 z) ⟨i.val,by omega⟩ k 0 : ℝ) : ℂ) =
        ((v i * p85_2_probabilityJet M c d (p86_G_e0 w) i k 0 : ℝ) : ℂ)
      rw [hu i,p86_91_prefix_probability hMN a b c d ha hb z w hz hw k i hk])
  have hr := congrArg Complex.re h
  simpa only [Complex.re_sum, Complex.ofReal_re] using hr

#print axioms p86_91_prefix_sum
#print axioms p86_91_prefix_power
#print axioms p86_91_prefix_state
#print axioms p86_91_prefix_probability
#print axioms p86_91_probability_tail
#print axioms p86_91_prefix_moment
end
end Lanzarini
