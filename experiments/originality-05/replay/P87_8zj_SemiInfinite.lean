import P87_8zg_SemiInfinite
import P87_8zj_Sufficiency
namespace Lanzarini
noncomputable section
theorem p878zj_semiInfinite_weighted (a c b d : ℕ → ℝ)
    (C R β A : ℝ) (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1) (hβ : 0 < β) (hA : 1 ≤ A)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (wK wQ : ℕ → ℝ) (m : ℕ)
    (hal : ∀ n : ℕ, n ≤ m → |a n-a 0| ≤ A) (hcl : ∀ n : ℕ, n ≤ m → |c n-c 0| ≤ A)
    (hbl : ∀ n : ℕ, n < m → |b (n+1)| ≤ A) (hdl : ∀ n : ℕ, n < m → |d (n+1)| ≤ A)
    (hbp : ∀ n : ℕ, n < m → β ≤ b (n+1)) (hdp : ∀ n : ℕ, n < m → β ≤ d (n+1))
    (hwK : ∀ j, 1 ≤ j → j ≤ m → 0 < wK j)
    (hwQ : ∀ j, 1 ≤ j → j ≤ m → 0 < wQ j) :
    let M := 2*m+2
    let E := p878zj_norm wK wQ
       (fun j => p878ze_KCoeff a b (2*j)-p878ze_KCoeff c d (2*j))
       (fun j => p878ze_QCoeff a b (2*j)-p878ze_QCoeff c d (2*j)) m *
       p878zj_gain M A β wK wQ m
    (∀ n, n ≤ m → |(a n-a 0)-(c n-c 0)| ≤ E) ∧
    (∀ n, n+1 ≤ m → |b (n+1)-d (n+1)| ≤ E) := by
  dsimp only
  let M := 2*m+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a' : Fin M → ℝ := fun i => a i.val-a 0
  let c' : Fin M → ℝ := fun i => c i.val-c 0
  let b' := p878_finB M b
  let d' := p878_finB M d
  have hz : z.val=0 := rfl
  have hmM : m < M := by dsimp [M]; omega
  have hK' (j : ℕ) (hj : j ≤ m) :
      p878zd_Kcoeff M a' b' z (2*j)-p878zd_Kcoeff M c' d' z (2*j) =
      p878ze_KCoeff a b (2*j)-p878ze_KCoeff c d (2*j) := by
    have hr : 2*j+1 < M := by dsimp [M]; omega
    rw [←(p878zg_cut_coefficients a b M z hz C R hC hR hCR ha hb (2*j) hr).1,
      ←(p878zg_cut_coefficients c d M z hz C R hC hR hCR hc hd (2*j) hr).1]
  have hQ' (j : ℕ) (hj : j ≤ m) :
      p878za_scalarTaylorCoefficient M a' b' z (2*j)-p878za_scalarTaylorCoefficient M c' d' z (2*j) =
      p878ze_QCoeff a b (2*j)-p878ze_QCoeff c d (2*j) := by
    have hr : 2*j+1 < M := by dsimp [M]; omega
    rw [←(p878zg_cut_coefficients a b M z hz C R hC hR hCR ha hb (2*j) hr).2,
      ←(p878zg_cut_coefficients c d M z hz C R hC hR hCR hc hd (2*j) hr).2]
  let e := p878zj_norm wK wQ
       (fun j => p878ze_KCoeff a b (2*j)-p878ze_KCoeff c d (2*j))
       (fun j => p878ze_QCoeff a b (2*j)-p878ze_QCoeff c d (2*j)) m
  have hn : p878zj_distance a' c' b' d' z wK wQ m ≤ e := by
    have h := (p878zj_norm_le_iff wK wQ _ _ m e).mp (show e ≤ e from le_rfl)
    apply (p878zj_norm_le_iff wK wQ _ _ m e).mpr
    refine ⟨h.1,?_,?_⟩
    · intro j hj hjm
      rw [hK' j hjm]
      exact h.2.1 j hj hjm
    · intro j hj hjm
      rw [hQ' j hjm]
      exact h.2.2 j hj hjm
  obtain ⟨ea,eb⟩ := p878zj_weighted_prefix a' c' b' d' z hz
    (by simp [a',hz]) (by simp [c',hz]) A β hA hβ
    wK wQ m hmM (fun i hi => hal i.val hi) (fun i hi => hcl i.val hi)
    (fun i hi => hbl i.val hi) (fun i hi => hdl i.val hi)
    (fun i hi => hbp i.val hi) (fun i hi => hdp i.val hi) hwK hwQ
  have hh := mul_le_mul_of_nonneg_right hn (p878zj_gain_nonneg M A β wK wQ m)
  constructor
  · intro n hn
    exact (ea ⟨n,by omega⟩ hn).trans hh
  · intro n hn
    exact (eb ⟨n,by omega⟩ hn).trans hh

#print axioms p878zj_semiInfinite_weighted
end
end Lanzarini
