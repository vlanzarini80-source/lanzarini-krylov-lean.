import P87_8zd_Statements
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 600000
variable {N : ℕ}

-- Prefix reconstruction, with only the jets needed for that prefix.
theorem p878ze_prefix (a c b d : Fin N → ℝ) (z : Fin N) (hz : z.val=0)
    (L : ℕ) (hL : L ≤ N) (h0 : a z=c z)
    (hbp : ∀ i, i.val+1 < N → 0 < b i) (hdp : ∀ i, i.val+1 < N → 0 < d i)
    (hK : ∀ m, 1 ≤ m → m < L → iteratedDeriv (2*m) (p878zd_K N a b z) 0 =
      iteratedDeriv (2*m) (p878zd_K N c d z) 0)
    (hQ : ∀ m, 1 ≤ m → m < L → iteratedDeriv (2*m) (p878zb_Q N a b z) 0 =
      iteratedDeriv (2*m) (p878zb_Q N c d z) 0) :
    (∀ i : Fin N, i.val < L → a i=c i) ∧ (∀ i : Fin N, i.val+1 < L → b i=d i) := by
  induction L with
  | zero => exact ⟨by intros; omega, by intros; omega⟩
  | succ m ih =>
    by_cases hm : m=0
    · subst m
      constructor
      · intro i hi
        have hs : i=z := Fin.ext (by omega)
        rw [hs,h0]
      · intro i hi; omega
    have hmN : m < N := by omega
    obtain ⟨ha,hb⟩ := ih (by omega) (fun n hn hl => hK n hn (by omega))
      (fun n hn hl => hQ n hn (by omega))
    obtain ⟨hedge,hdiag⟩ := p878zd_identify_step a c b d m (by omega) hmN ha hb hbp hdp z hz
      (hK m (by omega) (by omega)) (hQ m (by omega) (by omega))
    constructor
    · intro i hi
      by_cases h : i.val < m
      · exact ha i h
      have hs : i=⟨m,hmN⟩ := Fin.ext (by simp; omega)
      rw [hs,hdiag]
    · intro i hi
      by_cases h : i.val+1 < m
      · exact hb i h
      have hs : i=⟨m-1,by omega⟩ := Fin.ext (by simp; omega)
      rw [hs,hedge]

theorem p878ze_centered_prefix (a c b d : Fin N → ℝ) (z : Fin N) (hz : z.val=0)
    (L : ℕ) (hL : L ≤ N)
    (hbp : ∀ i, i.val+1 < N → 0 < b i) (hdp : ∀ i, i.val+1 < N → 0 < d i)
    (hK : ∀ m, 1 ≤ m → m < L → iteratedDeriv (2*m) (p878zd_K N a b z) 0 =
      iteratedDeriv (2*m) (p878zd_K N c d z) 0)
    (hQ : ∀ m, 1 ≤ m → m < L → iteratedDeriv (2*m) (p878zd_Qcenter N a b z) 0 =
      iteratedDeriv (2*m) (p878zd_Qcenter N c d z) 0) :
    (∀ i : Fin N, i.val < L → a i-a z=c i-c z) ∧ (∀ i : Fin N, i.val+1 < L → b i=d i) := by
  apply p878ze_prefix (fun i => a i-a z) (fun i => c i-c z) b d z hz L hL (by simp) hbp hdp
  · intro m hm hl
    simpa only [sub_eq_add_neg,p878zd_K_gauge] using hK m hm hl
  · intro m hm hl
    rw [p878zd_Q_center,p878zd_Q_center]
    exact hQ m hm hl


#print axioms p878ze_prefix
#print axioms p878ze_centered_prefix
end
end Lanzarini
