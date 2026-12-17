import P87_8ze_Group
import P87_8ze_Identification
open Filter
open scoped Topology
namespace Lanzarini
noncomputable section

-- Extends the reconstruction theorem to the actual evolution groups,
-- using exactly the local-orbit conjunct of Proposition 10.1.
theorem p878ze_group_identification (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1))
    (U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU : ∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k)
    (hV : ∀ t k, 3*C*|t| < 1 → V t (p871_powerL2 c d k)=p873_series c d (t:ℂ) k)
    (hK : ∀ m, 1 ≤ m → iteratedDeriv (2*m) (p878ze_groupK a b U) 0 =
      iteratedDeriv (2*m) (p878ze_groupK c d V) 0)
    (hQ : ∀ m, 1 ≤ m → iteratedDeriv (2*m) (p878ze_groupQ a b U) 0 =
      iteratedDeriv (2*m) (p878ze_groupQ c d V) 0) :
    (∀ n, a n-c n=a 0-c 0) ∧ (∀ n, b (n+1)=d (n+1)) := by
  obtain ⟨ku,qu⟩ := p878ze_group_germ a b C R hC hR hCR ha hb U hU
  obtain ⟨kv,qv⟩ := p878ze_group_germ c d C R hC hR hCR hc hd V hV
  apply p878ze_semiInfinite_identification a c b d C R hC hR hCR ha hc hb hd hbp hdp
  · intro m hm
    exact (ku.iteratedDeriv_eq (2*m)).symm.trans ((hK m hm).trans (kv.iteratedDeriv_eq (2*m)))
  · intro m hm
    exact (qu.iteratedDeriv_eq (2*m)).symm.trans ((hQ m hm).trans (qv.iteratedDeriv_eq (2*m)))

#print axioms p878ze_group_identification
end
end Lanzarini
