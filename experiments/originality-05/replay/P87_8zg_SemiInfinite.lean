import P87_8zg_Propagation
open scoped ENNReal Topology
namespace Lanzarini
noncomputable section

-- For a cut of length M, the centered entries and the padded last edge
-- are bounded by this conservative common constant.
def p878zg_cutSize (C : ℝ) (M : ℕ) : ℝ := max 1 (2*C*M)

theorem p878zg_centered_cut_bound (a : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1)) (M : ℕ) (i : Fin M) :
    |a i.val-a 0| ≤ p878zg_cutSize C M := by
  have hi : (i.val:ℝ)+1 ≤ (M:ℝ) := by exact_mod_cast (show i.val+1 ≤ M by omega)
  have hM : (1:ℝ) ≤ M := by have h := i.isLt; exact_mod_cast (show 1 ≤ M by omega)
  calc
    _ ≤ |a i.val|+|a 0| := by simpa using abs_sub_le (a i.val) 0 (a 0)
    _ ≤ C*((i.val:ℝ)+1)+C*((0:ℝ)+1) := by simpa using add_le_add (ha i.val) (ha 0)
    _ ≤ 2*C*M := by push_cast; nlinarith [mul_le_mul_of_nonneg_left hi hC.le, mul_le_mul_of_nonneg_left hM hC.le]
    _ ≤ _ := le_max_right _ _

theorem p878zg_edge_cut_bound (b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (M : ℕ) (i : Fin M) :
    |b (i.val+1)| ≤ p878zg_cutSize C M := by
  have hi : (i.val:ℝ)+1 ≤ (M:ℝ) := by exact_mod_cast (show i.val+1 ≤ M by omega)
  have hM : (1:ℝ) ≤ M := by have h := i.isLt; exact_mod_cast (show 1 ≤ M by omega)
  calc
    _ ≤ C*(((i.val+1:ℕ):ℝ)+1) := hb _
    _ ≤ 2*C*M := by push_cast; nlinarith [mul_le_mul_of_nonneg_left hi hC.le, mul_le_mul_of_nonneg_left hM hC.le]
    _ ≤ _ := le_max_right _ _

-- Exact transfer of the normalized Taylor data to a centered finite cut.
-- This uses P87.8ze, rather than approximating the infinite tail numerically.
theorem p878zg_cut_coefficients (a b : ℕ → ℝ) (M : ℕ)
    (z : Fin M) (hz : z.val=0)
    (C R : ℝ) (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (r : ℕ) (hr : r+1 < M) :
    p878ze_KCoeff a b r =
      p878zd_Kcoeff M (fun i => a i.val-a 0) (p878_finB M b) z r ∧
    p878ze_QCoeff a b r =
      p878za_scalarTaylorCoefficient M (fun i => a i.val-a 0) (p878_finB M b) z r := by
  obtain ⟨_,_,hk,hq⟩ := p878ze_KQ_analytic_jet a b C R hC hR hCR ha hb
  obtain ⟨hkj,hqj⟩ := p878ze_finite_jets M a b z hz C R hC hR hCR ha hb r hr
  have hgK : p878zd_K M (fun i => a i.val-a 0) (p878_finB M b) z =
      p878zd_K M (p878_finA M a) (p878_finB M b) z := by
    simpa [p878_finA,sub_eq_add_neg] using p878zd_K_gauge (p878_finA M a) (p878_finB M b) z (-a 0)
  have hgQ : p878zb_Q M (fun i => a i.val-a 0) (p878_finB M b) z =
      p878zd_Qcenter M (p878_finA M a) (p878_finB M b) z := by
    change _ = (fun t => p878zb_Q M (p878_finA M a) (p878_finB M b) z t +
      (p878_finA M a z)*p878zd_K M (p878_finA M a) (p878_finB M b) z t)
    simpa only [p878_finA,hz] using p878zd_Q_center (p878_finA M a) (p878_finB M b) z
  constructor
  · rw [hk r,p878zd_K_deriv,hgK,hkj]
  · rw [hq r,p878zb_Q_deriv,hgQ,hqj]

-- The quantitative stability theorem for half-line Jacobi data:
-- for depth m, choose one finite cut 2*m+2 and use all observations up
-- to degree 2*m, with arbitrary nonnegative tolerances implied by hK,hQ.
theorem p878zg_semiInfinite_prefix_stability (a c b d : ℕ → ℝ)
    (C R β : ℝ) (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1) (hβ : 0 < β)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, β ≤ b (n+1)) (hdp : ∀ n : ℕ, β ≤ d (n+1))
    (εK εQ : ℕ → ℝ) (m : ℕ)
    (hK : ∀ j, 1 ≤ j → j ≤ m → |p878ze_KCoeff a b (2*j)-p878ze_KCoeff c d (2*j)| ≤ εK j)
    (hQ : ∀ j, 1 ≤ j → j ≤ m → |p878ze_QCoeff a b (2*j)-p878ze_QCoeff c d (2*j)| ≤ εQ j) :
    let M := 2*m+2
    let E := p878zg_error M (p878zg_cutSize C M) β εK εQ m
    (∀ n, n ≤ m → |(a n-a 0)-(c n-c 0)| ≤ E) ∧
    (∀ n, n+1 ≤ m → |b (n+1)-d (n+1)| ≤ E) := by
  dsimp only
  let M := 2*m+2
  let A := p878zg_cutSize C M
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a' : Fin M → ℝ := fun i => a i.val-a 0
  let c' : Fin M → ℝ := fun i => c i.val-c 0
  let b' := p878_finB M b
  let d' := p878_finB M d
  have hz : z.val=0 := rfl
  have hmM : m < M := by dsimp [M]; omega
  have hK' (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      |p878zd_Kcoeff M a' b' z (2*j)-p878zd_Kcoeff M c' d' z (2*j)| ≤ εK j := by
    have hr : 2*j+1 < M := by dsimp [M]; omega
    rw [←(p878zg_cut_coefficients a b M z hz C R hC hR hCR ha hb (2*j) hr).1,
      ←(p878zg_cut_coefficients c d M z hz C R hC hR hCR hc hd (2*j) hr).1]
    exact hK j hj hjm
  have hQ' (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
      |p878za_scalarTaylorCoefficient M a' b' z (2*j)-p878za_scalarTaylorCoefficient M c' d' z (2*j)| ≤ εQ j := by
    have hr : 2*j+1 < M := by dsimp [M]; omega
    rw [←(p878zg_cut_coefficients a b M z hz C R hC hR hCR ha hb (2*j) hr).2,
      ←(p878zg_cut_coefficients c d M z hz C R hC hR hCR hc hd (2*j) hr).2]
    exact hQ j hj hjm
  obtain ⟨ea,eb⟩ := p878zg_finite_prefix_stability a' c' b' d' z hz
    (by simp [a',hz]) (by simp [c',hz]) A β (le_max_left _ _) hβ
    (p878zg_centered_cut_bound a C hC ha M) (p878zg_centered_cut_bound c C hC hc M)
    (p878zg_edge_cut_bound b C hC hb M) (p878zg_edge_cut_bound d C hC hd M)
    (fun i _ => hbp i.val) (fun i _ => hdp i.val) εK εQ m hmM hK' hQ'
  constructor
  · intro n hn
    exact ea ⟨n,by omega⟩ hn
  · intro n hn
    exact eb ⟨n,by omega⟩ hn

#print axioms p878zg_centered_cut_bound
#print axioms p878zg_edge_cut_bound
#print axioms p878zg_cut_coefficients
#print axioms p878zg_semiInfinite_prefix_stability
end
end Lanzarini
