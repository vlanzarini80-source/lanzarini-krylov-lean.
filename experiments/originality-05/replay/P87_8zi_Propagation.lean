import P87_8zi_Adaptive
import P87_8zi_Factorial
namespace Lanzarini
noncomputable section

def p878zi_edgeBound {N : ℕ} (b : Fin N → ℝ) (A β : ℝ) (m : ℕ) (ε E : ℝ) : ℝ :=
  (ε+p878zi_LK N A (2*m)*E)/p878zi_edgeScale b β m

def p878zi_diagBound {N : ℕ} (b : Fin N → ℝ) (A β : ℝ) (m : ℕ) (ε E : ℝ) : ℝ :=
  (ε+p878zi_LQ N A (2*m)*E)/p878zi_diagScale b m

def p878zi_next {N : ℕ} (b : Fin N → ℝ) (A β : ℝ) (m : ℕ) (εK εQ E : ℝ) : ℝ :=
  let X := max E (p878zi_edgeBound b A β m εK E)
  max X (p878zi_diagBound b A β m εQ X)

def p878zi_error {N : ℕ} (b : Fin N → ℝ) (A β : ℝ) (εK εQ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => p878zi_next b A β (m+1) (εK (m+1)) (εQ (m+1))
      (p878zi_error b A β εK εQ m)

theorem p878zi_error_nonneg {N : ℕ} (b : Fin N → ℝ) (A β : ℝ) (εK εQ : ℕ → ℝ) (m : ℕ) :
    0 ≤ p878zi_error b A β εK εQ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [p878zi_error]
    unfold p878zi_next
    exact ih.trans ((le_max_left _ _).trans (le_max_left _ _))

-- One genuine perturbative reconstruction step: compare via hybrids with
-- exact common prefixes for the certified leading coefficient identities.
set_option maxHeartbeats 1500000 in
theorem p878zi_stable_step {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (A β E εK εQ : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hE : 0 ≤ E)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hbp : ∀ i, i.val < m → β ≤ b i) (hdp : ∀ i, i.val < m → β ≤ d i)
    (hae : ∀ i, i.val < m → |a i-c i| ≤ E)
    (hbe : ∀ i, i.val+1 < m → |b i-d i| ≤ E)
    (hK : |p878zd_Kcoeff N a b z (2*m)-p878zd_Kcoeff N c d z (2*m)| ≤ εK)
    (hQ : |p878za_scalarTaylorCoefficient N a b z (2*m)-
      p878za_scalarTaylorCoefficient N c d z (2*m)| ≤ εQ) :
    |b ⟨m-1,by omega⟩-d ⟨m-1,by omega⟩| ≤ p878zi_edgeBound b A β m εK E ∧
    |a ⟨m,hmN⟩-c ⟨m,hmN⟩| ≤ p878zi_diagBound b A β m εQ
      (max E (p878zi_edgeBound b A β m εK E)) := by
  let a' : Fin N → ℝ := fun i => if i.val < m then a i else c i
  let bK : Fin N → ℝ := fun i => if i.val+1 < m then b i else d i
  let bQ : Fin N → ℝ := fun i => if i.val < m then b i else d i
  let e := p878zi_edgeBound b A β m εK E
  let X := max E e
  let i : Fin N := ⟨m-1,by omega⟩
  let u : Fin N := ⟨m,hmN⟩
  have haz : a' z=0 := by simp [a',hz,show 0 < m by omega,h0a]
  have hap (j : Fin N) (hj : j.val < m) : a j=a' j := by simp [a',hj]
  have hbk (j : Fin N) (hj : j.val+1 < m) : b j=bK j := by simp [bK,hj]
  have hbq (j : Fin N) (hj : j.val < m) : b j=bQ j := by simp [bQ,hj]
  have haa (j : Fin N) : |a' j| ≤ A := by by_cases h : j.val < m <;> simp [a',h,ha,hc]
  have hba (j : Fin N) : |bK j| ≤ A := by by_cases h : j.val+1 < m <;> simp [bK,h,hb,hd]
  have hqa (j : Fin N) : |bQ j| ≤ A := by by_cases h : j.val < m <;> simp [bQ,h,hb,hd]
  have hbkp (j : Fin N) (hj : j.val < m) : β ≤ bK j := by
    by_cases h : j.val+1 < m <;> simp [bK,h,hbp j hj,hdp j hj]
  have ha'e (j : Fin N) : |a' j-c j| ≤ E := by
    by_cases h : j.val < m
    · simpa [a',h] using hae j h
    · simp [a',h,hE]
  have hbke (j : Fin N) : |bK j-d j| ≤ E := by
    by_cases h : j.val+1 < m
    · simpa [bK,h] using hbe j h
    · simp [bK,h,hE]
  have hiK : bK i=d i := by
    have h : ¬ i.val+1 < m := by dsimp [i]; omega
    simp [bK,h]
  have hKerr := p878zi_K_lipschitz a' c bK d A E hA hE haa hc hba hd ha'e hbke z hz (2*m)
  have he := p878zi_edge_adaptive_bound a a' b bK z hz h0a haz m hm hmN β hβ hbp hbkp hap hbk
  change p878zi_edgeScale b β m*|b i-bK i| ≤ _ at he
  rw [hiK] at he
  have hKe : |p878zd_Kcoeff N a b z (2*m)-p878zd_Kcoeff N a' bK z (2*m)| ≤
      εK+p878zi_LK N A (2*m)*E := by
    exact (abs_sub_le _ (p878zd_Kcoeff N c d z (2*m)) _).trans
      (add_le_add hK (by rw [abs_sub_comm]; exact hKerr))
  have hedge : |b i-d i| ≤ e := by
    unfold e p878zi_edgeBound
    apply (le_div_iff₀ (p878zi_edgeScale_pos b β hβ m hm hmN hbp)).mpr
    rw [mul_comm]
    exact he.trans hKe
  have hX : 0 ≤ X := hE.trans (le_max_left _ _)
  have ha'X (j : Fin N) : |a' j-c j| ≤ X := (ha'e j).trans (le_max_left _ _)
  have hbqe (j : Fin N) : |bQ j-d j| ≤ X := by
    by_cases hj : j.val < m
    · by_cases h : j.val+1 < m
      · rw [show bQ j=b j by simp [bQ,hj]]; exact (hbe j h).trans (le_max_left E e)
      · have hj' : j=i := Fin.ext (by dsimp [i]; omega)
        rw [hj']
        have hi : i.val < m := by dsimp [i]; omega
        rw [show bQ i=b i by simp [bQ,hi]]; exact hedge.trans (le_max_right E e)
    · simp [bQ,hj,hX]
  have hQerr := p878zi_Q_lipschitz a' c bQ d A X hA hX haa hc hqa hd ha'X hbqe z hz (2*m)
  have hdg := (p878zi_diag_adaptive_exact a a' b bQ z hz h0a haz m hm hmN hap hbq).le
  have hu : a' u=c u := by simp [a',u]
  change p878zi_diagScale b m*|a u-a' u| ≤ _ at hdg
  rw [hu] at hdg
  have hQe : |p878za_scalarTaylorCoefficient N a b z (2*m)-
      p878za_scalarTaylorCoefficient N a' bQ z (2*m)| ≤ εQ+p878zi_LQ N A (2*m)*X := by
    exact (abs_sub_le _ (p878za_scalarTaylorCoefficient N c d z (2*m)) _).trans
      (add_le_add hQ (by rw [abs_sub_comm]; exact hQerr))
  refine ⟨hedge,?_⟩
  unfold p878zi_diagBound
  apply (le_div_iff₀ (p878zi_diagScale_pos b β hβ m hm hmN hbp)).mpr
  rw [mul_comm]
  exact hdg.trans hQe

-- Explicit recursive prefix error, with no equality assumptions on noisy
-- previously reconstructed coefficients.
theorem p878zi_finite_prefix_stability {N : ℕ} (a c b d : Fin N → ℝ)
    (z : Fin N) (hz : z.val=0) (h0a : a z=0) (h0c : c z=0)
    (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (εK εQ : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (hbp : ∀ i, i.val < m → β ≤ b i) (hdp : ∀ i, i.val < m → β ≤ d i)
    (hK : ∀ j, 1 ≤ j → j ≤ m → |p878zd_Kcoeff N a b z (2*j)-p878zd_Kcoeff N c d z (2*j)| ≤ εK j)
    (hQ : ∀ j, 1 ≤ j → j ≤ m → |p878za_scalarTaylorCoefficient N a b z (2*j)-
      p878za_scalarTaylorCoefficient N c d z (2*j)| ≤ εQ j) :
    (∀ i, i.val ≤ m → |a i-c i| ≤ p878zi_error b A β εK εQ m) ∧
    (∀ i, i.val+1 ≤ m → |b i-d i| ≤ p878zi_error b A β εK εQ m) := by
  induction m with
  | zero =>
    constructor
    · intro i hi
      have he : i=z := Fin.ext (by omega)
      simp [he,h0a,h0c,p878zi_error]
    · intro i hi; omega
  | succ m ih =>
    obtain ⟨ea,eb⟩ := ih (by omega)
      (fun i hi => hbp i (by omega)) (fun i hi => hdp i (by omega))
      (fun j hj hkl => hK j hj (by omega))
      (fun j hj hkl => hQ j hj (by omega))
    let E := p878zi_error b A β εK εQ m
    let e := p878zi_edgeBound b A β (m+1) (εK (m+1)) E
    let X := max E e
    let q := p878zi_diagBound b A β (m+1) (εQ (m+1)) X
    have hE : 0 ≤ E := p878zi_error_nonneg b A β εK εQ m
    obtain ⟨he,hq⟩ := p878zi_stable_step a c b d z hz h0a h0c (m+1) (by omega) hmN
      A β E (εK (m+1)) (εQ (m+1)) hA hβ hE ha hc hb hd hbp hdp
      (fun i hi => ea i (by omega)) (fun i hi => eb i (by omega))
      (hK (m+1) (by omega) le_rfl) (hQ (m+1) (by omega) le_rfl)
    change _ ≤ e at he
    change _ ≤ q at hq
    have hEn : p878zi_error b A β εK εQ (m+1)=max X q := rfl
    rw [hEn]
    constructor
    · intro i hi
      by_cases hh : i.val ≤ m
      · exact (ea i hh).trans ((le_max_left E e).trans (le_max_left X q))
      · have hs : i=⟨m+1,hmN⟩ := Fin.ext (by simp; omega)
        rw [hs]
        exact hq.trans (le_max_right X q)
    · intro i hi
      by_cases hh : i.val+1 ≤ m
      · exact (eb i hh).trans ((le_max_left E e).trans (le_max_left X q))
      · have hs : i=⟨m+1-1,by omega⟩ := Fin.ext (by simp; omega)
        rw [hs]
        exact he.trans ((le_max_right E e).trans (le_max_left X q))

#print axioms p878zi_error_nonneg
#print axioms p878zi_stable_step
#print axioms p878zi_finite_prefix_stability
end
end Lanzarini
