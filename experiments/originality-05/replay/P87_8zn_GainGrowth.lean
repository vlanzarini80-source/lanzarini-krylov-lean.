import P87_8zn_Gain
import P87_8zj_GainObstruction
namespace Lanzarini
noncomputable section
open scoped BigOperators
theorem p878zn_LQ_lower_exp (N m : ℕ) (hm : 1 ≤ m) (hmN : m < N) (hN : 3 ≤ N) :
    (3:ℝ)^(2*m)/p878zg_D m ≤ p878zi_LQ N 1 (2*m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3 : (3:ℝ) ≤ N := by exact_mod_cast hN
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
    · calc
        _ ≤ (3:ℝ)^(2*m) := (div_le_iff₀ hD0).mpr (by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤3) (2*m)])
        _ ≤ _ := by
          unfold p878zg_LQ
          calc
            (3:ℝ)^(2*m) = 1^2*1^3*1*(3*1)^(2*m) := by simp
            _ ≤ _ := by gcongr
    · calc
        _ ≤ (3:ℝ)^(2*m) := (div_le_iff₀ hD0).mpr (by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤3) (2*m)])
        _ ≤ _ := by
          unfold p878zh_SQ
          calc
            (3:ℝ)^(2*m) = 1^2*1*1*(3*1)^(2*m) := by simp
            _ ≤ _ := by gcongr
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
      _ = (1/p878zg_D m)*(3:ℝ)^(2*m) := by ring
      _ ≤ ((2:ℝ)^(2*m)/((2*m).factorial:ℝ))*(3:ℝ)^(2*m) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = ((2:ℝ)^(2*m)/((2*m).factorial:ℝ))*1*1*1*(3*1)^(2*m) := by simp
      _ ≤ _ := by gcongr

theorem p878zn_gain_exp_step (N m : ℕ) (hm : 1 ≤ m) (hmN : m < N) (hN : 3 ≤ N)
    (εK εQ : ℕ → ℝ) (hq : 0 ≤ εQ m) :
    (2*(3:ℝ)^(2*m))*p878zi_error (fun _ : Fin N => (1:ℝ)) 1 1 εK εQ (m-1) ≤
      p878zi_error (fun _ : Fin N => (1:ℝ)) 1 1 εK εQ m := by
  let b : Fin N → ℝ := fun _ => 1
  let E := p878zi_error b 1 1 εK εQ (m-1)
  let X := max E (p878zi_edgeBound b 1 1 m (εK m) E)
  have hE : 0 ≤ E := p878zi_error_nonneg _ _ _ _ _ _
  have hX : E ≤ X := le_max_left _ _
  have hX0 : 0 ≤ X := hE.trans hX
  have hD := p878zg_D_pos m hm
  have hLQ := p878zn_LQ_lower_exp N m hm hmN hN
  have hτ : p878zi_diagScale b m=1/(2*p878zg_D m) := by
    rw [p878zj_const_diagScale N m hmN 1]; simp [p878zg_diagScale]
  have hbound : (2*(3:ℝ)^(2*m))*E ≤ p878zi_diagBound b 1 1 m (εQ m) X := by
    unfold p878zi_diagBound
    rw [hτ]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = ((3:ℝ)^(2*m)/p878zg_D m)*E := by field_simp
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_right hLQ hE
        have h2 := mul_le_mul_of_nonneg_left hX (p878zi_LQ_nonneg N 1 (by norm_num) (2*m))
        linarith
  rw [show m=(m-1)+1 by omega, p878zi_error]
  simp only [show m-1+1=m by omega]
  exact hbound.trans (le_max_right _ _)


theorem p878zn_gain_quadratic_lower (N m : ℕ) (hm : 1 ≤ m) (hmN : m < N) (hN : 3 ≤ N)
    (wK wQ : ℕ → ℝ) (hwQ : ∀ j, 1 ≤ j → j ≤ m → 0 < wQ j) :
    (3:ℝ)^(m*(m-1))*(2/wQ 1) ≤ p878zj_gain N 1 1 wK wQ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m=0
    · subst m
      simpa [p878zj_gain,mul_one_div] using
        p878zj_gain_first N hmN (fun j => 1/wK j) (fun j => 1/wQ j)
    · have h := ih (by omega) (by omega) (fun j hj hjm => hwQ j hj (by omega))
      have hd := p878zn_gain_exp_step N (m+1) (by omega) hmN hN (fun j => 1/wK j) (fun j => 1/wQ j)
        (by have := hwQ (m+1) (by omega) le_rfl; positivity)
      rw [show m+1-1=m by omega] at hd
      unfold p878zj_gain at h ⊢
      have hh : (3:ℝ)^((m+1)*(m+1-1)) = (3:ℝ)^(2*m)*(3:ℝ)^(m*(m-1)) := by
        have hsub : m=m-1+1 := by omega
        have he : (m+1)*(m+1-1)=2*m+m*(m-1) := by
          conv_lhs => rw [show m+1-1=m by omega]
          calc
            _ = m*(m+1) := Nat.mul_comm _ _
            _ = m*(2+(m-1)) := by congr 1; omega
            _ = _ := by ring
        rw [he,pow_add]
      rw [hh]
      calc
        _ = (3:ℝ)^(2*m)*((3:ℝ)^(m*(m-1))*(2/wQ 1)) := by ring
        _ ≤ (3:ℝ)^(2*m)*p878zi_error (fun _ : Fin N => (1:ℝ)) 1 1 (fun j => 1/wK j) (fun j => 1/wQ j) m :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ (2*(3:ℝ)^(2*(m+1)))*p878zi_error (fun _ : Fin N => (1:ℝ)) 1 1 (fun j => 1/wK j) (fun j => 1/wQ j) m := by
          apply mul_le_mul_of_nonneg_right _ (p878zi_error_nonneg _ _ _ _ _ _)
          rw [show 2*(m+1)=2*m+2 by omega,pow_add]
          nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤3) (2*m)]
        _ ≤ _ := hd
end
end Lanzarini
