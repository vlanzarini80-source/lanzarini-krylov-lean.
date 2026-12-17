import P87_8ze_FiniteBridge
import P87_8ze_Prefix
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 600000
-- Identification of the semi-infinite coefficients, from genuine derivatives
-- of both analytic observables. No constraints on the unused b 0.
theorem p878ze_semiInfinite_identification (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1))
    (hK : ∀ m, 1 ≤ m → iteratedDeriv (2*m) (p878ze_K a b) 0 =
      iteratedDeriv (2*m) (p878ze_K c d) 0)
    (hQ : ∀ m, 1 ≤ m → iteratedDeriv (2*m) (p878ze_Q a b) 0 =
      iteratedDeriv (2*m) (p878ze_Q c d) 0) :
    (∀ n, a n-c n=a 0-c 0) ∧ (∀ n, b (n+1)=d (n+1)) := by
  have hp (n : ℕ) :
      a n-a 0=c n-c 0 ∧ b (n+1)=d (n+1) := by
    let M := 2*n+4
    let L := n+2
    let z : Fin M := ⟨0,by dsimp [M]; omega⟩
    have hz : z.val=0 := rfl
    have hL : L ≤ M := by dsimp [M,L]; omega
    have hK' (m : ℕ) (hm : 1 ≤ m) (hl : m < L) :
        iteratedDeriv (2*m) (p878zd_K M (p878_finA M a) (p878_finB M b) z) 0 =
        iteratedDeriv (2*m) (p878zd_K M (p878_finA M c) (p878_finB M d) z) 0 := by
      have hr : 2*m+1 < M := by dsimp [L] at hl; dsimp [M]; omega
      exact (p878ze_finite_jets M a b z hz C R hC hR hCR ha hb (2*m) hr).1.symm.trans
        ((hK m hm).trans (p878ze_finite_jets M c d z hz C R hC hR hCR hc hd (2*m) hr).1)
    have hQ' (m : ℕ) (hm : 1 ≤ m) (hl : m < L) :
        iteratedDeriv (2*m) (p878zd_Qcenter M (p878_finA M a) (p878_finB M b) z) 0 =
        iteratedDeriv (2*m) (p878zd_Qcenter M (p878_finA M c) (p878_finB M d) z) 0 := by
      have hr : 2*m+1 < M := by dsimp [L] at hl; dsimp [M]; omega
      exact (p878ze_finite_jets M a b z hz C R hC hR hCR ha hb (2*m) hr).2.symm.trans
        ((hQ m hm).trans (p878ze_finite_jets M c d z hz C R hC hR hCR hc hd (2*m) hr).2)
    obtain ⟨hdiag,hedge⟩ := p878ze_centered_prefix (p878_finA M a) (p878_finA M c)
      (p878_finB M b) (p878_finB M d) z hz L hL
      (fun i _ => hbp i.val) (fun i _ => hdp i.val) hK' hQ'
    let i : Fin M := ⟨n,by dsimp [M]; omega⟩
    exact ⟨hdiag i (by dsimp [i,L]; omega), hedge i (by dsimp [i,L]; omega)⟩
  exact ⟨fun n => by linarith [(hp n).1],fun n => (hp n).2⟩

#print axioms p878ze_prefix
#print axioms p878ze_centered_prefix
#print axioms p878ze_semiInfinite_identification
end
end Lanzarini
