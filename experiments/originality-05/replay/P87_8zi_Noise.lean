import P87_8zi_Propagation
namespace Lanzarini
noncomputable section

-- Positive homogeneity holds exactly, not only an inequality.
theorem p878zi_error_homogeneous {N : ℕ} (b : Fin N → ℝ)
    (A β t : ℝ) (ht : 0 ≤ t) (εK εQ : ℕ → ℝ) (m : ℕ) :
    p878zi_error b A β (fun j => t*εK j) (fun j => t*εQ j) m =
      t*p878zi_error b A β εK εQ m := by
  induction m with
  | zero => simp [p878zi_error]
  | succ m ih =>
    rw [p878zi_error,p878zi_error,ih]
    unfold p878zi_next p878zi_edgeBound p878zi_diagBound
    rw [show (t*εK (m+1)+p878zi_LK N A (2*(m+1))*(t*p878zi_error b A β εK εQ m))/p878zi_edgeScale b β (m+1) =
      t*((εK (m+1)+p878zi_LK N A (2*(m+1))*p878zi_error b A β εK εQ m)/p878zi_edgeScale b β (m+1)) by ring]
    rw [←mul_max_of_nonneg _ _ ht]
    let X := max (p878zi_error b A β εK εQ m) ((εK (m+1)+p878zi_LK N A (2*(m+1))*p878zi_error b A β εK εQ m)/p878zi_edgeScale b β (m+1))
    change max (t*X) ((t*εQ (m+1)+p878zi_LQ N A (2*(m+1))*(t*X))/p878zi_diagScale b (m+1)) = t*max X ((εQ (m+1)+p878zi_LQ N A (2*(m+1))*X)/p878zi_diagScale b (m+1))
    rw [show (t*εQ (m+1)+p878zi_LQ N A (2*(m+1))*(t*X))/p878zi_diagScale b (m+1) = t*((εQ (m+1)+p878zi_LQ N A (2*(m+1))*X)/p878zi_diagScale b (m+1)) by ring]
    rw [←mul_max_of_nonneg _ _ ht]

-- Monotonicity in either input error channel on the observed prefix.
theorem p878zi_error_mono {N : ℕ} (b : Fin N → ℝ)
    (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (εK εQ ηK ηQ : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (hbp : ∀ i, i.val < m → β ≤ b i)
    (hK : ∀ j, 1 ≤ j → j ≤ m → εK j ≤ ηK j)
    (hQ : ∀ j, 1 ≤ j → j ≤ m → εQ j ≤ ηQ j) :
    p878zi_error b A β εK εQ m ≤ p878zi_error b A β ηK ηQ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hh := ih (by omega) (fun i hi => hbp i (by omega))
      (fun j hj hkl => hK j hj (by omega)) (fun j hj hkl => hQ j hj (by omega))
    rw [p878zi_error,p878zi_error]
    unfold p878zi_next
    apply max_le_max
    · apply max_le_max hh
      unfold p878zi_edgeBound
      apply div_le_div_of_nonneg_right _ (p878zi_edgeScale_pos b β hβ (m+1) (by omega) hmN hbp).le
      exact add_le_add (hK _ (by omega) le_rfl) (mul_le_mul_of_nonneg_left hh (p878zi_LK_nonneg N A (by linarith) _))
    · unfold p878zi_diagBound
      apply div_le_div_of_nonneg_right _ (p878zi_diagScale_pos b β hβ (m+1) (by omega) hmN hbp).le
      apply add_le_add (hQ _ (by omega) le_rfl)
      apply mul_le_mul_of_nonneg_left _ (p878zi_LQ_nonneg N A (by linarith) _)
      apply max_le_max hh
      unfold p878zi_edgeBound
      apply div_le_div_of_nonneg_right _ (p878zi_edgeScale_pos b β hβ (m+1) (by omega) hmN hbp).le
      exact add_le_add (hK _ (by omega) le_rfl) (mul_le_mul_of_nonneg_left hh (p878zi_LK_nonneg N A (by linarith) _))

theorem p878zi_max_add_bound (a b c d : ℝ) :
    max (a+c) (b+d) ≤ max a b + max c d :=
  max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

-- Each stage is a monotone sublinear map of its noisy coefficient inputs.
theorem p878zi_error_subadditive {N : ℕ} (b : Fin N → ℝ)
    (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (εK εQ ηK ηQ : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (hbp : ∀ i, i.val < m → β ≤ b i) :
    p878zi_error b A β (fun j => εK j+ηK j) (fun j => εQ j+ηQ j) m ≤
      p878zi_error b A β εK εQ m+p878zi_error b A β ηK ηQ m := by
  induction m with
  | zero => simp [p878zi_error]
  | succ m ih =>
    have h := ih (by omega) (fun i hi => hbp i (by omega))
    rw [p878zi_error,p878zi_error,p878zi_error]
    unfold p878zi_next
    let E := p878zi_error b A β εK εQ m
    let F := p878zi_error b A β ηK ηQ m
    let G := p878zi_error b A β (fun j => εK j+ηK j) (fun j => εQ j+ηQ j) m
    let j := m+1
    let e := p878zi_edgeBound b A β j (εK j) E
    let f := p878zi_edgeBound b A β j (ηK j) F
    let g := p878zi_edgeBound b A β j (εK j+ηK j) G
    have hg : g ≤ e+f := by
      unfold g e f p878zi_edgeBound
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ (p878zi_edgeScale_pos b β hβ j (by dsimp [j]; omega) hmN hbp).le
      calc
        _ ≤ εK j+ηK j+p878zi_LK N A (2*j)*(E+F) :=
          add_le_add_left (mul_le_mul_of_nonneg_left h (p878zi_LK_nonneg N A (by linarith) _)) _
        _ = _ := by ring
    let X := max E e
    let Y := max F f
    let Z := max G g
    have hZ : Z ≤ X+Y := (max_le_max h hg).trans (p878zi_max_add_bound E e F f)
    let q := p878zi_diagBound b A β j (εQ j) X
    let r := p878zi_diagBound b A β j (ηQ j) Y
    let s := p878zi_diagBound b A β j (εQ j+ηQ j) Z
    have hs : s ≤ q+r := by
      unfold s q r p878zi_diagBound
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ (p878zi_diagScale_pos b β hβ j (by dsimp [j]; omega) hmN hbp).le
      calc
        _ ≤ εQ j+ηQ j+p878zi_LQ N A (2*j)*(X+Y) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hZ (p878zi_LQ_nonneg N A (by linarith) _)) _
        _ = _ := by ring
    exact (max_le_max hZ hs).trans (p878zi_max_add_bound X q Y r)

-- Separate certified gains for K and Q when one error channel is more
-- accurate than the other, instead of treating both by their maximum.
theorem p878zi_two_channel_gain {N : ℕ} (b : Fin N → ℝ)
    (A β u v : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (εK εQ : ℕ → ℝ) (m : ℕ) (hmN : m < N)
    (hbp : ∀ i, i.val < m → β ≤ b i)
    (hK : ∀ j, 1 ≤ j → j ≤ m → εK j ≤ u)
    (hQ : ∀ j, 1 ≤ j → j ≤ m → εQ j ≤ v) :
    p878zi_error b A β εK εQ m ≤
      u*p878zi_error b A β (fun _ => 1) (fun _ => 0) m+
      v*p878zi_error b A β (fun _ => 0) (fun _ => 1) m := by
  calc
    _ ≤ p878zi_error b A β (fun _ => u) (fun _ => v) m :=
      p878zi_error_mono b A β hA hβ εK εQ _ _ m hmN hbp hK hQ
    _ = p878zi_error b A β (fun _ => u*1+v*0) (fun _ => u*0+v*1) m := by simp
    _ ≤ _ := by
      have h := p878zi_error_subadditive b A β hA hβ (fun _ => u*1) (fun _ => u*0)
        (fun _ => v*0) (fun _ => v*1) m hmN hbp
      rw [p878zi_error_homogeneous b A β u hu (fun _ => 1) (fun _ => 0) m,
        p878zi_error_homogeneous b A β v hv (fun _ => 0) (fun _ => 1) m] at h
      exact h

#print axioms p878zi_error_homogeneous
#print axioms p878zi_error_mono
#print axioms p878zi_max_add_bound
#print axioms p878zi_error_subadditive
#print axioms p878zi_two_channel_gain
end
end Lanzarini
