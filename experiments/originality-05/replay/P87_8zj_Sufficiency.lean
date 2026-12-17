import P87_8zj_Norm
import P87_8zj_Uniform
import P87_8zi_Localized
namespace Lanzarini
noncomputable section

-- Positive weights: worst-case unit-ball tolerances are reciprocal weights.
def p878zj_gain (N : ℕ) (A β : ℝ) (wK wQ : ℕ → ℝ) (m : ℕ) : ℝ :=
  p878zi_error (fun _ : Fin N => β) A β (fun j => 1/wK j) (fun j => 1/wQ j) m

theorem p878zj_gain_nonneg (N : ℕ) (A β : ℝ) (wK wQ : ℕ → ℝ) (m : ℕ) :
    0 ≤ p878zj_gain N A β wK wQ m := p878zi_error_nonneg _ _ _ _ _ _

-- Exact operator criterion for the comparison recurrence, not a claim that
-- all error vectors arise from pairs of physical Jacobi chains.
theorem p878zj_gain_criterion (N : ℕ) (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (wK wQ : ℕ → ℝ) (m : ℕ) (hmN : m < N) (L : ℝ)
    (hwK : ∀ j, 1 ≤ j → j ≤ m → 0 < wK j)
    (hwQ : ∀ j, 1 ≤ j → j ≤ m → 0 < wQ j) :
    p878zj_gain N A β wK wQ m ≤ L ↔
      ∀ εK εQ : ℕ → ℝ,
        (∀ j, 1 ≤ j → j ≤ m → εK j ≤ 1/wK j) →
        (∀ j, 1 ≤ j → j ≤ m → εQ j ≤ 1/wQ j) →
        p878zi_error (fun _ : Fin N => β) A β εK εQ m ≤ L := by
  constructor
  · intro h εK εQ hK hQ
    exact (p878zi_error_mono (fun _ : Fin N => β) A β hA hβ εK εQ _ _ m hmN (fun _ _ => le_rfl) hK hQ).trans h
  · intro h
    exact h _ _ (by intros; rfl) (by intros; rfl)

theorem p878zj_error_weighted {N : ℕ} (b : Fin N → ℝ)
    (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (wK wQ x y : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (hbp : ∀ i, i.val < m → β ≤ b i)
    (hwK : ∀ j, 1 ≤ j → j ≤ m → 0 < wK j)
    (hwQ : ∀ j, 1 ≤ j → j ≤ m → 0 < wQ j) :
    p878zi_error b A β (fun j => |x j|) (fun j => |y j|) m ≤
      p878zj_norm wK wQ x y m*p878zj_gain N A β wK wQ m := by
  let E := p878zj_norm wK wQ x y m
  have hE : 0 ≤ E := p878zj_norm_nonneg _ _ _ _ _
  obtain ⟨_,hk,hq⟩ := (p878zj_norm_le_iff wK wQ x y m E).mp le_rfl
  have hk' (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) : |x j| ≤ E*(1/wK j) := by
    rw [mul_one_div]
    exact (le_div_iff₀ (hwK j hj hjm)).mpr (by rw [mul_comm]; exact hk j hj hjm)
  have hq' (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) : |y j| ≤ E*(1/wQ j) := by
    rw [mul_one_div]
    exact (le_div_iff₀ (hwQ j hj hjm)).mpr (by rw [mul_comm]; exact hq j hj hjm)
  calc
    _ ≤ p878zi_error (fun _ : Fin N => β) A β (fun j => |x j|) (fun j => |y j|) m :=
      p878zj_error_le_uniform b A β hA hβ _ _ m hmN hbp (fun j _ _ => abs_nonneg _) (fun j _ _ => abs_nonneg _)
    _ ≤ p878zi_error (fun _ : Fin N => β) A β (fun j => E*(1/wK j)) (fun j => E*(1/wQ j)) m :=
      p878zi_error_mono _ A β hA hβ _ _ _ _ m hmN (fun _ _ => le_rfl) hk' hq'
    _ = _ := p878zi_error_homogeneous _ A β E hE _ _ m

-- True physical bound for any fixed positive weights, with local assumptions.
theorem p878zj_weighted_prefix {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (wK wQ : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (ha : ∀ i, i.val ≤ m → |a i| ≤ A) (hc : ∀ i, i.val ≤ m → |c i| ≤ A)
    (hb : ∀ i, i.val < m → |b i| ≤ A) (hd : ∀ i, i.val < m → |d i| ≤ A)
    (hbp : ∀ i, i.val < m → β ≤ b i) (hdp : ∀ i, i.val < m → β ≤ d i)
    (hwK : ∀ j, 1 ≤ j → j ≤ m → 0 < wK j)
    (hwQ : ∀ j, 1 ≤ j → j ≤ m → 0 < wQ j) :
    (∀ i, i.val ≤ m → |a i-c i| ≤ p878zj_distance a c b d z wK wQ m*p878zj_gain N A β wK wQ m) ∧
    (∀ i, i.val+1 ≤ m → |b i-d i| ≤ p878zj_distance a c b d z wK wQ m*p878zj_gain N A β wK wQ m) := by
  let x j := p878zd_Kcoeff N a b z (2*j)-p878zd_Kcoeff N c d z (2*j)
  let y j := p878za_scalarTaylorCoefficient N a b z (2*j)-p878za_scalarTaylorCoefficient N c d z (2*j)
  obtain ⟨ea,eb⟩ := p878zi_local_prefix_stability a c b d z hz h0a h0c A β hA hβ
    (fun j => |x j|) (fun j => |y j|) m hmN ha hc hb hd hbp hdp
    (by intros; rfl) (by intros; rfl)
  have h := p878zj_error_weighted b A β hA hβ wK wQ x y m hmN hbp hwK hwQ
  exact ⟨fun i hi => (ea i hi).trans h,fun i hi => (eb i hi).trans h⟩

-- Explicit channel-specific weights, chosen before seeing any chain or data.
-- They depend on the reconstruction horizon and prior bounds N,A,beta.
def p878zj_gainK (N : ℕ) (A β : ℝ) (m : ℕ) : ℝ :=
  p878zi_error (fun _ : Fin N => β) A β (fun _ => 1) (fun _ => 0) m
def p878zj_gainQ (N : ℕ) (A β : ℝ) (m : ℕ) : ℝ :=
  p878zi_error (fun _ : Fin N => β) A β (fun _ => 0) (fun _ => 1) m

def p878zj_weightK (N : ℕ) (A β : ℝ) (m : ℕ) : ℝ := max 1 (2*p878zj_gainK N A β m)
def p878zj_weightQ (N : ℕ) (A β : ℝ) (m : ℕ) : ℝ := max 1 (2*p878zj_gainQ N A β m)

theorem p878zj_half_gain (g : ℝ) (hg : 0 ≤ g) : (1/max 1 (2*g))*g ≤ 1/2 := by
  have hpos : 0 < max 1 (2*g) := (by norm_num : (0:ℝ) < 1).trans_le (le_max_left _ _)
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ hpos).mpr
  linarith [le_max_right (1:ℝ) (2*g)]

theorem p878zj_constructed_gain_le_one (N : ℕ) (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (m : ℕ) (hmN : m < N) :
    p878zj_gain N A β (fun _ => p878zj_weightK N A β m)
      (fun _ => p878zj_weightQ N A β m) m ≤ 1 := by
  let b : Fin N → ℝ := fun _ => β
  let u := 1/p878zj_weightK N A β m
  let v := 1/p878zj_weightQ N A β m
  have hu : 0 ≤ u := by unfold u p878zj_weightK; positivity
  have hv : 0 ≤ v := by unfold v p878zj_weightQ; positivity
  have h := p878zi_two_channel_gain b A β u v hA hβ hu hv (fun _ => u) (fun _ => v) m hmN
    (fun _ _ => le_rfl) (by intros; rfl) (by intros; rfl)
  have hk := p878zj_half_gain (p878zj_gainK N A β m) (p878zi_error_nonneg b A β _ _ _)
  have hq := p878zj_half_gain (p878zj_gainQ N A β m) (p878zi_error_nonneg b A β _ _ _)
  change p878zj_gain N A β _ _ m ≤ _ at h
  change _ ≤ (1/2:ℝ) at hk hq
  have hh : u*p878zj_gainK N A β m+v*p878zj_gainQ N A β m ≤ 1 := by
    dsimp [u,v,p878zj_weightK,p878zj_weightQ]
    linarith
  exact h.trans hh

theorem p878zj_constructed_uniform_inverse {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (m : ℕ) (hmN : m < N)
    (ha : ∀ i, i.val ≤ m → |a i| ≤ A) (hc : ∀ i, i.val ≤ m → |c i| ≤ A)
    (hb : ∀ i, i.val < m → |b i| ≤ A) (hd : ∀ i, i.val < m → |d i| ≤ A)
    (hbp : ∀ i, i.val < m → β ≤ b i) (hdp : ∀ i, i.val < m → β ≤ d i) :
    let wK := fun _ : ℕ => p878zj_weightK N A β m
    let wQ := fun _ : ℕ => p878zj_weightQ N A β m
    let e := p878zj_distance a c b d z wK wQ m
    (∀ i, i.val ≤ m → |a i-c i| ≤ e) ∧
    (∀ i, i.val+1 ≤ m → |b i-d i| ≤ e) := by
  dsimp only
  let wK := fun _ : ℕ => p878zj_weightK N A β m
  let wQ := fun _ : ℕ => p878zj_weightQ N A β m
  have wk : ∀ j, 1 ≤ j → j ≤ m → 0 < wK j := by
    intro j _ _
    exact (by norm_num : (0:ℝ) < 1).trans_le (le_max_left _ _)
  have wq : ∀ j, 1 ≤ j → j ≤ m → 0 < wQ j := by
    intro j _ _
    exact (by norm_num : (0:ℝ) < 1).trans_le (le_max_left _ _)
  obtain ⟨ea,eb⟩ := p878zj_weighted_prefix a c b d z hz h0a h0c A β hA hβ wK wQ m hmN ha hc hb hd hbp hdp wk wq
  have h := mul_le_mul_of_nonneg_left (p878zj_constructed_gain_le_one N A β hA hβ m hmN)
    (p878zj_distance_nonneg a c b d z wK wQ m)
  rw [mul_one] at h
  exact ⟨fun i hi => (ea i hi).trans h,fun i hi => (eb i hi).trans h⟩

#print axioms p878zj_gain_nonneg
#print axioms p878zj_gain_criterion
#print axioms p878zj_error_weighted
#print axioms p878zj_weighted_prefix
#print axioms p878zj_half_gain
#print axioms p878zj_constructed_gain_le_one
#print axioms p878zj_constructed_uniform_inverse
end
end Lanzarini
