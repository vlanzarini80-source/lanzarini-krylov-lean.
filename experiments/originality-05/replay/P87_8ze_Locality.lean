import P87_8ze_Mixed
open Filter
open scoped ENNReal Topology BigOperators
namespace Lanzarini
noncomputable section

theorem p878ze_shift_cut_eq (M : ℕ) (hM : 0 < M) (a b : ℕ → ℝ)
    (m s k : ℕ) (hk : k+s < M) (z : ℂ) :
    p878_numberedShift a (p877_cut_b M b) m s k z = p878_numberedShift a b m s k z := by
  unfold p878_numberedShift
  congr 1
  apply lp.ext
  funext n
  change (p877_number m n:ℂ)*p871_power a (p877_cut_b M b) (k+s) n =
    (p877_number m n:ℂ)*p871_power a b (k+s) n
  rw [p877_cut_power_eq M hM a b, p871_truncation_locality M a b (k+s) hk]

theorem p878ze_mixCoeff_cut (M : ℕ) (hM : 0 < M) (a b : ℕ → ℝ)
    (s r : ℕ) (hr : r+s < M) :
    p878ze_mixCoeff a (p877_cut_b M b) s r = p878ze_mixCoeff a b s r := by
  unfold p878ze_mixCoeff
  apply Finset.sum_congr rfl
  intro pq hp
  have he := Finset.mem_antidiagonal.mp hp
  rw [p878ze_shift_cut_eq M hM a b 1 0 pq.1 (by omega),
    p878ze_shift_cut_eq M hM a b 0 s pq.2 (by omega)]

theorem p878ze_joint_cut_jets (M : ℕ) (hM : 0 < M) (a b : ℕ → ℝ)
    (C R : ℝ) (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (r : ℕ) (hr : r+1 < M) :
    iteratedDeriv r (p878ze_K a (p877_cut_b M b)) 0 = iteratedDeriv r (p878ze_K a b) 0 ∧
    iteratedDeriv r (p878ze_Q a (p877_cut_b M b)) 0 = iteratedDeriv r (p878ze_Q a b) 0 := by
  obtain ⟨_,_,hk,hq⟩ := p878ze_KQ_analytic_jet a b C R hC hR hCR ha hb
  obtain ⟨_,_,hkc,hqc⟩ := p878ze_KQ_analytic_jet a (p877_cut_b M b) C R hC hR hCR ha
    (p877_cut_growth M b C hC hb)
  have he0 := p878ze_mixCoeff_cut M hM a b 0 r (by omega)
  have he1 := p878ze_mixCoeff_cut M hM a b 1 r hr
  have hk' : p878ze_KCoeff a (p877_cut_b M b) r = p878ze_KCoeff a b r := by
    unfold p878ze_KCoeff
    rw [he0]
  have hq' : p878ze_QCoeff a (p877_cut_b M b) r = p878ze_QCoeff a b r := by
    unfold p878ze_QCoeff
    rw [he1,hk']
  rw [hkc r,hk r] at hk'
  rw [hqc r,hq r] at hq'
  have hn : (r.factorial:ℝ) ≠ 0 := by positivity
  exact ⟨(div_left_inj' hn).mp hk',(div_left_inj' hn).mp hq'⟩

#print axioms p878ze_shift_cut_eq
#print axioms p878ze_mixCoeff_cut
#print axioms p878ze_joint_cut_jets
end
end Lanzarini
