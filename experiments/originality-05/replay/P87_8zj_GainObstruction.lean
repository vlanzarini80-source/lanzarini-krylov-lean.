import P87_8zj_Sufficiency
namespace Lanzarini
noncomputable section
open scoped BigOperators

-- A lower bound on the *certified majorant*, not on the true physical
-- Taylor map: the current positive recursion loses sign cancellation.
theorem p878zj_LQ_lower (N m : ℕ) (hm : 1 ≤ m) (hmN : m < N) :
    1/p878zg_D m ≤ p878zi_LQ N 1 (2*m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hr : (1:ℝ) ≤ (2*m:ℕ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  have hr' : (1:ℝ) ≤ (2*m+1:ℕ) := by exact_mod_cast (show 1 ≤ 2*m+1 by omega)
  have hf : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hD : 1 ≤ p878zg_D m := by
    unfold p878zg_D
    calc
      (1:ℝ) = 1*1^2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  have hD0 := p878zg_D_pos m hm
  have hdiv : 1/p878zg_D m ≤ 1 := (div_le_one hD0).mpr hD
  unfold p878zi_LQ p878zh_LQ
  apply le_min
  · apply le_min
    · apply hdiv.trans
      unfold p878zg_LQ
      calc
        (1:ℝ) = 1^2*1^3*1*(1*1)^(2*m) := by simp
        _ ≤ _ := by gcongr
    · apply hdiv.trans
      unfold p878zh_SQ
      calc
        (1:ℝ) = 1^2*1*1*(1:ℝ)^(2*m) := by simp
        _ ≤ _ := by gcongr <;> norm_num
  · have hterm : ‖p878zb_phase m (2*m-m)‖ ≤ ∑ k ∈ Finset.range (2*m+1), ‖p878zb_phase k (2*m-k)‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg (p878zb_phase k (2*m-k))) (show m ∈ Finset.range (2*m+1) from Finset.mem_range.mpr (by omega))
    rw [p878zi_phase_sum,p878zi_phase_norm,show 2*m-m=m by omega] at hterm
    have hDfac : (m.factorial:ℝ)*(m.factorial:ℝ) ≤ p878zg_D m := by
      unfold p878zg_D
      calc
        _ = 1*(m.factorial:ℝ)^2 := by ring
        _ ≤ _ := by gcongr; linarith
    have hs : 1/p878zg_D m ≤ (2:ℝ)^(2*m)/((2*m).factorial:ℝ) :=
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hDfac).trans hterm
    unfold p878zi_FQ
    calc
      _ ≤ _ := hs
      _ = ((2:ℝ)^(2*m)/((2*m).factorial:ℝ))*1*1*1*1^(2*m) := by simp
      _ ≤ _ := by gcongr <;> norm_num

theorem p878zj_gain_doubles (N m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (εK εQ : ℕ → ℝ) (hq : 0 ≤ εQ m) :
    2*p878zi_error (fun _ : Fin N => (1:ℝ)) 1 1 εK εQ (m-1) ≤
      p878zi_error (fun _ : Fin N => (1:ℝ)) 1 1 εK εQ m := by
  let b : Fin N → ℝ := fun _ => 1
  let E := p878zi_error b 1 1 εK εQ (m-1)
  let X := max E (p878zi_edgeBound b 1 1 m (εK m) E)
  have hE : 0 ≤ E := p878zi_error_nonneg _ _ _ _ _ _
  have hX : E ≤ X := le_max_left _ _
  have hX0 : 0 ≤ X := hE.trans hX
  have hD := p878zg_D_pos m hm
  have hLQ := p878zj_LQ_lower N m hm hmN
  have hτ : p878zi_diagScale b m=1/(2*p878zg_D m) := by
    rw [p878zj_const_diagScale N m hmN 1]; simp [p878zg_diagScale]
  have hbound : 2*E ≤ p878zi_diagBound b 1 1 m (εQ m) X := by
    unfold p878zi_diagBound
    rw [hτ]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (1/p878zg_D m)*E := by field_simp
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_right hLQ hE
        have h2 := mul_le_mul_of_nonneg_left hX (p878zi_LQ_nonneg N 1 (by norm_num) (2*m))
        linarith
  rw [show m=(m-1)+1 by omega, p878zi_error]
  simp only [show m-1+1=m by omega]
  exact hbound.trans (le_max_right _ _)

theorem p878zj_gain_first (N : ℕ) (hN : 1 < N)
    (εK εQ : ℕ → ℝ) :
    2*εQ 1 ≤ p878zi_error (fun _ : Fin N => (1:ℝ)) 1 1 εK εQ 1 := by
  let b : Fin N → ℝ := fun _ => 1
  let X := max 0 (p878zi_edgeBound b 1 1 1 (εK 1) 0)
  have hX : 0 ≤ X := le_max_left _ _
  have hh : 2*εQ 1 ≤ p878zi_diagBound b 1 1 1 (εQ 1) X := by
    unfold p878zi_diagBound
    rw [p878zj_const_diagScale N 1 hN 1]
    have hτ : p878zg_diagScale 1 1=(1:ℝ)/2 := by norm_num [p878zg_diagScale,p878zg_D]
    rw [hτ]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1/2)).mpr
    nlinarith [mul_nonneg (p878zi_LQ_nonneg N 1 (by norm_num) 2) hX]
  change 2*εQ 1 ≤ max X (p878zi_diagBound b 1 1 1 (εQ 1) X)
  exact hh.trans (le_max_right _ _)

theorem p878zj_gain_lower_exp (N m : ℕ) (hm : 1 ≤ m) (hmN : m < N)
    (wK wQ : ℕ → ℝ) (hwQ : ∀ j, 1 ≤ j → j ≤ m → 0 < wQ j) :
    (2:ℝ)^m/wQ 1 ≤ p878zj_gain N 1 1 wK wQ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m=0
    · subst m
      simpa [p878zj_gain,pow_one,mul_one_div] using
        p878zj_gain_first N hmN (fun j => 1/wK j) (fun j => 1/wQ j)
    · have h := ih (by omega) (by omega) (fun j hj hjm => hwQ j hj (by omega))
      have hd := p878zj_gain_doubles N (m+1) hm hmN (fun j => 1/wK j) (fun j => 1/wQ j) (by have := hwQ (m+1) hm le_rfl; positivity)
      rw [show m+1-1=m by omega] at hd
      unfold p878zj_gain at h ⊢
      calc
        _ = 2*((2:ℝ)^m/wQ 1) := by rw [pow_succ]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h (by norm_num)).trans hd

-- No fixed positive finite weights can make *this majorant* uniformly
-- bounded in N,m, even for A=β=1. This says nothing about cancellation
-- or better estimates on physically realizable jets.
theorem p878zj_no_uniform_majorant (wK wQ : ℕ → ℝ)
    (hwQ : ∀ j, 1 ≤ j → 0 < wQ j) (L : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ L < p878zj_gain (m+1) 1 1 wK wQ m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (L*wQ 1))
  have hm1 : 1 ≤ m := by
    by_contra! h
    have hz : m=0 := by omega
    have hzR : (m:ℝ)=0 := by exact_mod_cast hz
    linarith [le_max_left (1:ℝ) (L*wQ 1)]
  have hw := hwQ 1 le_rfl
  have hpow : (m:ℝ) ≤ (2:ℝ)^m := by
    exact_mod_cast (show m ≤ 2^m from Nat.le_of_lt (Nat.lt_two_pow_self (n:=m)))
  have hL : L*wQ 1 < (2:ℝ)^m := lt_of_lt_of_le ((le_max_right 1 _).trans_lt hm) hpow
  exact ⟨m,hm1,((lt_div_iff₀ hw).mpr hL).trans_le (p878zj_gain_lower_exp (m+1) m hm1 (by omega) wK wQ (fun j hj _ => hwQ j hj))⟩

#print axioms p878zj_LQ_lower
#print axioms p878zj_gain_doubles
#print axioms p878zj_gain_first
#print axioms p878zj_gain_lower_exp
#print axioms p878zj_no_uniform_majorant
end
end Lanzarini
