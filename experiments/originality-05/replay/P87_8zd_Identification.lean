import P87_8zd_Physical
import P87_8zd_Qlocal
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

theorem p878zd_B_congr (b d : Fin N → ℝ) (m : ℕ) (h : ∀ i, i.val < m → b i=d i) :
    p878zb_B b m = p878zb_B d m := by
  unfold p878zb_B
  apply Finset.prod_congr rfl
  intro k hk
  split
  · rename_i hN
    exact h ⟨k,hN⟩ (Finset.mem_range.mp hk)
  · rfl

theorem p878zd_B_pos (b : Fin N → ℝ) (m : ℕ) (hm : m < N)
    (hb : ∀ i, i.val+1 < N → 0 < b i) : 0 < p878zb_B b m := by
  unfold p878zb_B
  apply Finset.prod_pos
  intro k hk
  have h : k < N := by have := Finset.mem_range.mp hk; omega
  rw [dif_pos h]
  exact hb ⟨k,h⟩ (by change k+1 < N; have := Finset.mem_range.mp hk; omega)

theorem p878zd_B_succ (b : Fin N → ℝ) (m : ℕ) (h : m < N) :
    p878zb_B b (m+1) = p878zb_B b m*b ⟨m,h⟩ := by
  simp [p878zb_B,Finset.prod_range_succ,h]

-- Given equality of the observed even jets, one step of the triangular
-- recovery fixes both the next edge and next centered diagonal.
theorem p878zd_identify_step (a c b d : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m) (hmN : m<N)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i)
    (hbp : ∀ i, i.val+1 < N → 0 < b i) (hdp : ∀ i, i.val+1 < N → 0 < d i)
    (z : Fin N) (hz : z.val=0)
    (hK : iteratedDeriv (2*m) (p878zd_K N a b z) 0 = iteratedDeriv (2*m) (p878zd_K N c d z) 0)
    (hQ : iteratedDeriv (2*m) (p878zb_Q N a b z) 0 = iteratedDeriv (2*m) (p878zb_Q N c d z) 0) :
    b ⟨m-1,by omega⟩ = d ⟨m-1,by omega⟩ ∧ a ⟨m,hmN⟩ = c ⟨m,hmN⟩ := by
  have hk := p878zd_K_physical_leading a c b d m hm ha hb z ⟨m,hmN⟩ hz rfl
  rw [hK,sub_self,zero_div] at hk
  have hden : 0 < (2*(m:ℝ)-1)*(m.factorial:ℝ)^2 := by
    have hl : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hp : 0 < 2*(m:ℝ)-1 := by linarith
    positivity
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : (p878zb_B b m)^2 = (p878zb_B d m)^2 := by
    have hs := (div_eq_zero_iff.mp hk.symm).resolve_right (ne_of_gt hden)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (ne_of_gt hmpos))
  have hp := p878zd_B_pos b m hmN hbp
  have hdp' := p878zd_B_pos d m hmN hdp
  have hprod : p878zb_B b m = p878zb_B d m := by nlinarith
  have hprev : p878zb_B b (m-1) = p878zb_B d (m-1) :=
    p878zd_B_congr b d (m-1) (by intro i hi; exact hb i (by omega))
  have hprevpos := p878zd_B_pos b (m-1) (by omega) hbp
  have h1 := p878zd_B_succ b (m-1) (by omega)
  have h2 := p878zd_B_succ d (m-1) (by omega)
  rw [show m-1+1=m by omega] at h1 h2
  rw [h1,h2,←hprev] at hprod
  have hedge : b ⟨m-1,by omega⟩ = d ⟨m-1,by omega⟩ :=
    (mul_left_cancel₀ (ne_of_gt hprevpos)) hprod
  have hb' : ∀ i : Fin N, i.val < m → b i=d i := by
    intro i hi
    by_cases hie : i.val+1 < m
    · exact hb i hie
    have hs : i = ⟨m-1,by omega⟩ := Fin.ext (by simp; omega)
    rw [hs,hedge]
  have hq := p878zd_Q_local_leading a c b d m hm ha hb' z ⟨m,hmN⟩ hz rfl
  rw [hQ,sub_self,zero_div] at hq
  have hqden : (2*(2*(m:ℝ)-1)*(m.factorial:ℝ)^2) ≠ 0 := by
    have hl : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hp : 0 < 2*(m:ℝ)-1 := by linarith
    positivity
  have hqzero := (div_eq_zero_iff.mp hq.symm).resolve_right hqden
  have hqmul : (a ⟨m,hmN⟩-c ⟨m,hmN⟩)*(p878zb_B b m)^2=0 := by linarith
  have hdiag : a ⟨m,hmN⟩=c ⟨m,hmN⟩ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hqmul).resolve_right (by positivity))
  exact ⟨hedge,hdiag⟩

-- Only physical edges (index < N-1) are identified, not the unused
-- padding parameter b[N-1]. The diagonal is in the common gauge.
theorem p878zd_identification (a c b d : Fin N → ℝ) (z : Fin N) (hz : z.val=0)
    (h0 : a z=c z) (hbp : ∀ i, i.val+1 < N → 0 < b i) (hdp : ∀ i, i.val+1 < N → 0 < d i)
    (hK : ∀ m, 1 ≤ m → m<N → iteratedDeriv (2*m) (p878zd_K N a b z) 0 = iteratedDeriv (2*m) (p878zd_K N c d z) 0)
    (hQ : ∀ m, 1 ≤ m → m<N → iteratedDeriv (2*m) (p878zb_Q N a b z) 0 = iteratedDeriv (2*m) (p878zb_Q N c d z) 0) :
    a=c ∧ (∀ i, i.val+1 < N → b i=d i) := by
  have hp (m : ℕ) (hmN : m≤N) : (∀ i : Fin N, i.val < m → a i=c i) ∧
      (∀ i : Fin N, i.val+1 < m → b i=d i) := by
    induction m with
    | zero => exact ⟨by intros; omega,by intros; omega⟩
    | succ m ih =>
      by_cases hm : m=0
      · subst m
        constructor
        · intro i hi
          have hs : i=z := Fin.ext (by omega)
          rw [hs,h0]
        · intro i hi; omega
      have hmN' : m<N := by omega
      obtain ⟨ha,hb⟩ := ih (by omega)
      obtain ⟨hedge,hdiag⟩ := p878zd_identify_step a c b d m (by omega) hmN' ha hb hbp hdp z hz
        (hK m (by omega) hmN') (hQ m (by omega) hmN')
      constructor
      · intro i hi
        by_cases h : i.val < m
        · exact ha i h
        have hs : i = ⟨m,hmN'⟩ := Fin.ext (by simp; omega)
        rw [hs,hdiag]
      · intro i hi
        by_cases h : i.val+1 < m
        · exact hb i h
        have hs : i = ⟨m-1,by omega⟩ := Fin.ext (by simp; omega)
        rw [hs,hedge]
  obtain ⟨ha,hb⟩ := hp N le_rfl
  exact ⟨funext (fun i => ha i i.isLt),hb⟩

-- Apply the preceding theorem to the two scalar-centered Hamiltonians.
theorem p878zd_centered_identification (a c b d : Fin N → ℝ) (z : Fin N) (hz : z.val=0)
    (hbp : ∀ i, i.val+1 < N → 0 < b i) (hdp : ∀ i, i.val+1 < N → 0 < d i)
    (hK : ∀ m, 1 ≤ m → m<N → iteratedDeriv (2*m) (p878zd_K N (fun i => a i-a z) b z) 0 = iteratedDeriv (2*m) (p878zd_K N (fun i => c i-c z) d z) 0)
    (hQ : ∀ m, 1 ≤ m → m<N → iteratedDeriv (2*m) (p878zb_Q N (fun i => a i-a z) b z) 0 = iteratedDeriv (2*m) (p878zb_Q N (fun i => c i-c z) d z) 0) :
    (∀ i, a i-c i=a z-c z) ∧ (∀ i, i.val+1 < N → b i=d i) := by
  obtain ⟨ha,hb⟩ := p878zd_identification (fun i => a i-a z) (fun i => c i-c z) b d z hz
    (by simp) hbp hdp hK hQ
  refine ⟨?_,hb⟩
  intro i
  have h := congrFun ha i
  linarith

#print axioms p878zd_B_congr
#print axioms p878zd_B_pos
#print axioms p878zd_B_succ
#print axioms p878zd_identify_step
#print axioms p878zd_identification
#print axioms p878zd_centered_identification
end
end Lanzarini
