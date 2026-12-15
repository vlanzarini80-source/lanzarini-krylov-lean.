import P87_8_DeficitClosure
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

-- The cutoff order needed to preserve the remainder of Theorem 8.1
-- and the rigidity criterion of Theorem 9.1.
theorem p878_cutoff_order (r M : ℕ) (hM : r+5 ≤ M) :
    2*r+8 ≤ 2*M-2 := by omega

theorem p878_bigO_order_reduce (f : ℝ → ℝ) (p q : ℕ) (hpq : p ≤ q)
    (h : f =O[𝓝 0] (fun t : ℝ => t^q)) :
    f =O[𝓝 0] (fun t : ℝ => t^p) := by
  obtain ⟨A,hA⟩ := Asymptotics.isBigO_iff.mp h
  have hA' : 0 ≤ max A 0 := le_max_right _ _
  have hb : ∀ᶠ t : ℝ in 𝓝 0, ‖f t‖ ≤ max A 0 * ‖t^q‖ := by
    filter_upwards [hA] with t ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  apply Asymptotics.IsBigO.of_bound (max A 0)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  filter_upwards [hb,hn] with t ht ht1
  simp only [Real.norm_eq_abs,abs_pow] at ht ⊢
  have hh : |t|^q ≤ |t|^p := by
    calc
      |t|^q = |t|^(p+(q-p)) := by rw [Nat.add_sub_of_le hpq]
      _ = |t|^p * |t|^(q-p) := pow_add _ _ _
      _ ≤ _ := by
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) ht1.le)
  exact ht.trans (mul_le_mul_of_nonneg_left hh hA')

theorem p878_asymptotic_bridge (D F P : ℝ → ℝ) (r M : ℕ)
    (hM : r+5 ≤ M)
    (hD : (fun t => D t-F t) =O[𝓝 0] (fun t : ℝ => t^(2*M-2)))
    (hF : (fun t => F t-P t) =O[𝓝 0] (fun t : ℝ => t^(2*r+8))) :
    (fun t => D t-P t) =O[𝓝 0] (fun t : ℝ => t^(2*r+8)) := by
  have h := (p878_bigO_order_reduce _ _ _ (p878_cutoff_order r M hM) hD).add hF
  convert h using 1
  funext t
  ring

theorem p878_rigidity_bridge (D F : ℝ → ℝ) (r M : ℕ)
    (hM : r+5 ≤ M)
    (hD : (fun t => D t-F t) =O[𝓝 0] (fun t : ℝ => t^(2*M-2))) :
    (D =O[𝓝 0] (fun t : ℝ => t^(2*r+8))) ↔
      (F =O[𝓝 0] (fun t : ℝ => t^(2*r+8))) := by
  have h := p878_bigO_order_reduce _ _ _ (p878_cutoff_order r M hM) hD
  constructor
  · intro hd
    have hh := hd.sub h
    convert hh using 1
    funext t
    ring
  · intro hf
    have hh := h.add hf
    convert hh using 1
    funext t
    ring

#print axioms p878_cutoff_order
#print axioms p878_bigO_order_reduce
#print axioms p878_asymptotic_bridge
#print axioms p878_rigidity_bridge
end
end Lanzarini
