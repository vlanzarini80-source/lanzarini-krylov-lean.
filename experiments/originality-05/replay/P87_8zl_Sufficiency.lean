import P87_8zl_WeightedParams
namespace Lanzarini
noncomputable section
open Filter
open scoped Topology

-- At prefix n≤m, we need even Taylor jets up to 2(m+1) for the
-- last edge b(m+1). The gain is inherited, not fitted to data.
def p878zl_gain (A β R : ℝ) (m : ℕ) : ℝ :=
  p878zj_gain (2*(m+1)+2) A β (fun j => R^(2*j)) (fun j => R^(2*j)) (m+1)

theorem p878zl_gain_nonneg (A β R : ℝ) (m : ℕ) : 0 ≤ p878zl_gain A β R m :=
  p878zj_gain_nonneg _ _ _ _ _ _

theorem p878zl_prefix_bound (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (m : ℕ) :
    (∀ n, n ≤ m → |a n-c n| ≤ p878zl_dataDist R a b c d*p878zl_gain A β R m) ∧
    (∀ n, n ≤ m → |b (n+1)-d (n+1)| ≤ p878zl_dataDist R a b c d*p878zl_gain A β R m) := by
  have hA0 : 0 < A := by linarith
  have hba := p878zl_edge_abs A β hβ a b ha
  have hda := p878zl_edge_abs A β hβ c d hc
  let w (j : ℕ) := R^(2*j)
  let L := p878zl_gain A β R m
  let D := p878zl_dataDist R a b c d
  let K (j : ℕ) := p878zl_dataK a b c d (2*j)
  let Q (j : ℕ) := p878zl_dataQ a b c d (2*j)
  have hn : p878zj_norm w w K Q (m+1) ≤ D := by
    apply (p878zj_norm_le_iff w w K Q (m+1) D).mpr
    refine ⟨p878zl_data_nonneg R hR.le a b c d,?_,?_⟩
    · intro j _ _
      simpa [w,K,D,mul_comm] using (p878zl_data_cell A β R hA hβ hR.le a b c d ha hc (2*j)).1
    · intro j _ _
      simpa [w,Q,D,mul_comm] using (p878zl_data_cell A β R hA hβ hR.le a b c d ha hc (2*j)).2
  have hw (j : ℕ) : 0 < w j := by dsimp [w]; positivity
  have hR' : 0 < 1/(6*A) := by positivity
  have hCR : 3*A*(1/(6*A)) < 1 := by field_simp; linarith
  have H := p878zj_semiInfinite_weighted a c b d A (1/(6*A)) β A hA0 hR' hCR hβ hA
    (p878zl_growth A hA0.le a ha.2.1) (p878zl_growth A hA0.le c hc.2.1)
    (p878zl_growth A hA0.le b hba) (p878zl_growth A hA0.le d hda) w w (m+1)
    (fun n _ => by simpa [ha.1] using ha.2.1 n) (fun n _ => by simpa [hc.1] using hc.2.1 n)
    (fun n _ => hba (n+1)) (fun n _ => hda (n+1))
    (fun n _ => (ha.2.2 (n+1)).1) (fun n _ => (hc.2.2 (n+1)).1)
    (fun j _ _ => hw j) (fun j _ _ => hw j)
  have hg : 0 ≤ L := p878zl_gain_nonneg A β R m
  have hh := mul_le_mul_of_nonneg_right hn hg
  change (∀ n, n ≤ m+1 → |(a n-a 0)-(c n-c 0)| ≤ p878zj_norm w w K Q (m+1)*L) ∧
    (∀ n, n+1 ≤ m+1 → |b (n+1)-d (n+1)| ≤ p878zj_norm w w K Q (m+1)*L) at H
  exact ⟨fun n hn' => (by simpa [ha.1,hc.1] using (H.1 n (by omega)).trans hh),
    fun n hn' => (H.2 n (by omega)).trans hh⟩

-- Max of a head error and a tail error. The second disjunct for edges
-- is essential: β=A means all physical edges are already fixed.
theorem p878zl_split_bound (A β R W τ : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R) (hτ : 0 ≤ τ)
    (w v a b c d : ℕ → ℝ) (hw : p878zl_weights W w v)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (m : ℕ)
    (htA : ∀ n, m<n → w n ≤ τ)
    (htB : β=A ∨ ∀ n, m<n → v n ≤ τ) :
    p878zl_paramDist w v a b c d ≤
      max (W*(p878zl_dataDist R a b c d*p878zl_gain A β R m)) (2*A*τ) := by
  obtain ⟨hda,hdb⟩ := p878zl_prefix_bound A β R hA hβ hR a b c d ha hc m
  apply (p878zl_param_le_iff A β W hA hβ w v a b c d hw ha hc _).mpr
  constructor
  · intro n
    by_cases hn : n ≤ m
    · exact (mul_le_mul (hw.2.1 n).2 (hda n hn) (abs_nonneg _) hw.1).trans (le_max_left _ _)
    · have h := mul_le_mul (htA n (by omega)) (p878zl_parameter_bounds A β hβ a b c d ha hc n).1 (abs_nonneg _) hτ
      exact (by simpa only [mul_comm τ (2*A)] using h.trans (le_max_right (W*(p878zl_dataDist R a b c d*p878zl_gain A β R m)) (τ*(2*A))))
  · intro n
    by_cases hn : n ≤ m
    · exact (mul_le_mul (hw.2.2 n).2 (hdb n hn) (abs_nonneg _) hw.1).trans (le_max_left _ _)
    · rcases htB with heq | ht
      · have hb : b (n+1)=A := le_antisymm (ha.2.2 _).2 (heq ▸ (ha.2.2 _).1)
        have hd : d (n+1)=A := le_antisymm (hc.2.2 _).2 (heq ▸ (hc.2.2 _).1)
        rw [hb,hd,sub_self,abs_zero,mul_zero]
        exact (by positivity : 0 ≤ 2*A*τ).trans (le_max_right _ _)
      · have h := mul_le_mul (ht n (by omega)) (p878zl_parameter_bounds A β hβ a b c d ha hc n).2 (abs_nonneg _) hτ
        exact (by simpa only [mul_comm τ (2*A)] using h.trans (le_max_right (W*(p878zl_dataDist R a b c d*p878zl_gain A β R m)) (τ*(2*A))))

def p878zl_decay (w : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → w n < ε

theorem p878zl_decay_iff_tendsto (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    p878zl_decay w ↔ Tendsto w atTop (𝓝 0) := by
  unfold p878zl_decay
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    apply eventually_atTop.2
    exact ⟨N,fun n hn => by simpa [Real.dist_eq,abs_of_nonneg (hw n)] using hN n hn⟩
  · intro h ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h ε hε)
    exact ⟨N,fun n hn => by simpa [Real.dist_eq,abs_of_nonneg (hw n)] using hN n hn⟩

-- A computable positive input tolerance once a tail cutoff m is chosen.
def p878zl_modulus (A β R W ε : ℝ) (m : ℕ) : ℝ :=
  ε/(2*(1+W*p878zl_gain A β R m))

theorem p878zl_modulus_pos (A β R W ε : ℝ) (hW : 0 ≤ W) (hε : 0 < ε) (m : ℕ) :
    0 < p878zl_modulus A β R W ε m := by
  have := p878zl_gain_nonneg A β R m
  unfold p878zl_modulus; positivity

theorem p878zl_modulus_bound (A β R W ε : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R) (hε : 0 < ε)
    (w v a b c d : ℕ → ℝ) (hw : p878zl_weights W w v)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (m : ℕ)
    (htA : ∀ n, m<n → w n ≤ ε/(4*A))
    (htB : β=A ∨ ∀ n, m<n → v n ≤ ε/(4*A))
    (hdata : p878zl_dataDist R a b c d < p878zl_modulus A β R W ε m) :
    p878zl_paramDist w v a b c d < ε := by
  have hA0 : 0 < A := by linarith
  have hg := p878zl_gain_nonneg A β R m
  have hW := hw.1
  let G := W*p878zl_gain A β R m
  have hG : 0 ≤ G := mul_nonneg hW hg
  have hd0 := p878zl_data_nonneg R hR.le a b c d
  have hhead : W*(p878zl_dataDist R a b c d*p878zl_gain A β R m) ≤ ε/2 := by
    have hh := mul_le_mul_of_nonneg_left hdata.le hG
    have hden : 0 < 2*(1+G) := by positivity
    have hhalf : G*(ε/(2*(1+G))) ≤ ε/2 := by
      rw [←mul_div_assoc]
      exact (div_le_iff₀ hden).mpr (by nlinarith)
    calc
      _ = G*p878zl_dataDist R a b c d := by dsimp [G]; ring
      _ ≤ G*(ε/(2*(1+G))) := hh
      _ ≤ _ := hhalf
  have htail : 2*A*(ε/(4*A))=ε/2 := by field_simp <;> norm_num
  have h := p878zl_split_bound A β R W (ε/(4*A)) hA hβ hR (by positivity) w v a b c d hw ha hc m htA htB
  exact (h.trans (max_le hhead htail.le)).trans_lt (by linarith)

def p878zl_uniform_inverse (A β R : ℝ) (w v : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a b c d : ℕ → ℝ, p878zl_admissible A β a b → p878zl_admissible A β c d →
      p878zl_dataDist R a b c d < δ → p878zl_paramDist w v a b c d < ε

theorem p878zl_decay_sufficient (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v)
    (hd : p878zl_decay w) (he : β=A ∨ p878zl_decay v) :
    p878zl_uniform_inverse A β R w v := by
  intro ε hε
  have hA0 : 0 < A := by linarith
  have hτ : 0 < ε/(4*A) := by positivity
  obtain ⟨M,hM⟩ := hd _ hτ
  have htail : ∃ m : ℕ, (∀ n, m<n → w n ≤ ε/(4*A)) ∧
      (β=A ∨ ∀ n, m<n → v n ≤ ε/(4*A)) := by
    rcases he with heq | hv
    · exact ⟨M,fun n hn => (hM n (by omega)).le,Or.inl heq⟩
    · obtain ⟨N,hN⟩ := hv _ hτ
      exact ⟨max M N,fun n hn => (hM n ((le_max_left M N).trans (Nat.le_of_lt hn))).le,
        Or.inr (fun n hn => (hN n ((le_max_right M N).trans (Nat.le_of_lt hn))).le)⟩
  obtain ⟨m,htA,htB⟩ := htail
  refine ⟨p878zl_modulus A β R W ε m,p878zl_modulus_pos A β R W ε hw.1 hε m,?_⟩
  intro a b c d ha hc hh
  exact p878zl_modulus_bound A β R W ε hA hβ hR hε w v a b c d hw ha hc m htA htB hh

#print axioms p878zl_gain_nonneg
#print axioms p878zl_prefix_bound
#print axioms p878zl_split_bound
#print axioms p878zl_decay_iff_tendsto
#print axioms p878zl_modulus_pos
#print axioms p878zl_modulus_bound
#print axioms p878zl_decay_sufficient
end
end Lanzarini
