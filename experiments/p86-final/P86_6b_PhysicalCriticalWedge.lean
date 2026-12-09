import P86_6_CriticalDiagonalWedge

namespace Lanzarini
noncomputable section

private abbrev Z (N : ℕ) (a b : Fin N → ℝ) (z i : Fin N) := p86_WZ N a b z i
private abbrev C (N : ℕ) (a b : Fin N → ℝ) (z i : Fin N) :=
  p86_3b_center N a b (p86_G_e0 z) i
private abbrev U (N : ℕ) (a b : Fin N → ℝ) (z i : Fin N) :=
  p86_3b_u N a b (p86_G_e0 z) i
private abbrev D (X Y : ℕ → ℝ → ℂ) := fun k t => X k t - Y k t

theorem p86_A_init (N : ℕ) (z : Fin N) (hz : z.val = 0) :
    p86_G_e0 z = (fun i : Fin N => if i.val = 0 then 1 else 0) := by
  funext i
  have h : i = z ↔ i.val = 0 := by
    constructor
    · intro e; rw [e, hz]
    · intro e; exact Fin.ext (e.trans hz.symm)
  simp [p86_G_e0, h]

theorem p86_A_center_zero (N : ℕ) (b : Fin N → ℝ) (z i : Fin N)
    (hz : z.val = 0) : C N (fun _ => 0) b z i 0 0 = (i.val : ℂ) := by
  unfold C p86_3b_center
  rw [p86_A_init N z hz]
  have h : p86_1_K N (fun _ => 0) b (fun j => if j.val = 0 then 1 else 0) 0 0 = 0 := by
    have hh := p86_3h_K_zero N b
    unfold p86_3h_K at hh
    rw [p85_2_moment_iteratedDeriv] at hh
    exact hh
  rw [h]
  simp

theorem p86_A_u_support (N : ℕ) (a b : Fin N → ℝ) (z i : Fin N)
    (hz : z.val = 0) (k : ℕ) (hk : k < i.val) : U N a b z i k 0 = 0 := by
  unfold U p86_3b_u
  apply p86_3g_product_zero _ _ 0 i.val
  · intro l hl; omega
  · exact p86_WZ_support N a b z i hz
  · omega

theorem p86_A_u_agree (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (ha : ∀ j : Fin N, j.val < m → a j = 0) (z i : Fin N)
    (hz : z.val = 0) (k : ℕ) (hk : k ≤ 2*m)
    (hi : k ≤ i.val ∨ k+i.val ≤ 2*m) :
    U N a b z i k 0 = U N (fun _ => 0) b z i k 0 := by
  unfold U p86_3b_u
  apply p86_W_product_agree _ _ _ _ 0 i.val k 0 0
  · intro l hl; omega
  · intro l hl; omega
  · exact p86_WZ_support N a b z i hz
  · exact p86_WZ_support N (fun _ => 0) b z i hz
  · intro l _ hl _
    exact p86_W_center_agree N a b m ha z i hz l (by omega)
  · intro l _ hl _
    exact p86_WZ_agree N a b m ha z i hz l (by omega)

theorem p86_A_u_first (N : ℕ) (b : Fin N → ℝ) (z i : Fin N)
    (hz : z.val = 0) :
    U N (fun _ => 0) b z i i.val 0 =
      (i.val : ℂ) * Z N (fun _ => 0) b z i i.val 0 := by
  change p86_3b_product (C N (fun _ => 0) b z i) (Z N (fun _ => 0) b z i) i.val 0 0 0 = _
  have h := p86_3i_product_leading (C N (fun _ => 0) b z i)
    (Z N (fun _ => 0) b z i) 0 i.val i.val 0 0
    (by intro l hl; omega) (p86_WZ_support N (fun _ => 0) b z i hz)
    (by omega) (by omega) (by omega)
  rw [h, p86_A_center_zero N b z i hz]
  simp

theorem p86_A_u_delta_first (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z j : Fin N) (hz : z.val = 0) (hj : j.val = m) :
    D (U N a b z j) (U N (fun _ => 0) b z j) (m+1) 0 =
      (m : ℂ) * D (Z N a b z j) (Z N (fun _ => 0) b z j) (m+1) 0 := by
  change p86_3b_product (C N a b z j) (Z N a b z j) (m+1) 0 0 0 -
    p86_3b_product (C N (fun _ => 0) b z j) (Z N (fun _ => 0) b z j) (m+1) 0 0 0 = _
  rw [p86_W_product_sub]
  have hc : p86_3b_product (D (C N a b z j) (C N (fun _ => 0) b z j))
      (Z N a b z j) (m+1) 0 0 0 = 0 := by
    apply p86_3g_product_zero _ _ (m+2) 0
    · intro l hl
      exact sub_eq_zero.mpr (p86_W_center_agree N a b m ha z j hz l (by omega))
    · intro l hl; omega
    · omega
  simp only [D] at hc
  rw [hc, zero_add]
  have hs : ∀ l < m+1, D (Z N a b z j) (Z N (fun _ => 0) b z j) l 0 = 0 := by
    intro l hl
    exact sub_eq_zero.mpr (p86_WZ_agree N a b m ha z j hz l (Or.inl (by omega)))
  have h := p86_3i_product_leading (C N (fun _ => 0) b z j)
    (D (Z N a b z j) (Z N (fun _ => 0) b z j)) 0 (m+1) (m+1) 0 0
    (by intro l hl; omega) hs (by omega) (by omega) (by omega)
  change p86_3b_product (C N (fun _ => 0) b z j) (D (Z N a b z j) (Z N (fun _ => 0) b z j)) (m+1) 0 0 0 = _
  rw [h, p86_A_center_zero N b z j hz]
  simp [hj]

theorem p86_A_wedge_delta (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i j : Fin N) (hz : z.val = 0) (hi : i.val = 1) (hj : j.val = m) :
    p86_3b_wedge N a b (p86_G_e0 z) i j (m+1) 0 -
      p86_3b_wedge N (fun _ => 0) b (p86_G_e0 z) i j (m+1) 0 =
      Z N (fun _ => 0) b z i 1 0 *
        D (Z N a b z j) (Z N (fun _ => 0) b z j) (m+1) 0 := by
  let X := Z N (fun _ => 0) b z i
  let Y := Z N (fun _ => 0) b z j
  let DY := D (Z N a b z j) Y
  let DU := D (U N a b z j) (U N (fun _ => 0) b z j)
  have h1 : p86_3b_product (D (U N a b z i) (U N (fun _ => 0) b z i))
      (fun l => Z N a b z j (l+1)) (m+1) 0 0 0 = 0 := by
    apply p86_3g_product_zero _ _ (2*m) 0
    · intro l hl
      exact sub_eq_zero.mpr (p86_A_u_agree N a b m ha z i hz l (by omega) (by omega))
    · intro l hl; omega
    · omega
  have h2 : p86_3b_product (U N (fun _ => 0) b z j)
      (fun l t => Z N a b z i (l+1) t - X (l+1) t) (m+1) 0 0 0 = 0 := by
    apply p86_3g_product_zero _ _ m (2*m-1)
    · intro l hl; exact p86_A_u_support N (fun _ => 0) b z j hz l (by omega)
    · intro l hl
      exact sub_eq_zero.mpr (p86_WZ_agree N a b m ha z i hz (l+1) (Or.inr (by omega)))
    · omega
  have h3 : p86_3b_product (U N (fun _ => 0) b z i) (fun l => DY (l+1))
      (m+1) 0 0 0 = ((m+1 : ℕ) : ℂ) * X 1 0 * DY (m+1) 0 := by
    have hs : ∀ l < m, DY (l+1) 0 = 0 := by
      intro l hl
      exact sub_eq_zero.mpr (p86_WZ_agree N a b m ha z j hz (l+1) (Or.inl (by omega)))
    have hu0 : ∀ l < 1, U N (fun _ => 0) b z i l 0 = 0 := by
      intro l hl
      exact p86_A_u_support N (fun _ => 0) b z i hz l (by omega)
    rw [p86_3i_product_leading (U N (fun _ => 0) b z i) (fun l => DY (l+1))
      1 m (m+1) 0 0 hu0 hs (by omega) (by omega) (by omega)]
    have hu := p86_A_u_first N b z i hz
    rw [hi] at hu
    simp [hu, X]
  have h4 : p86_3b_product DU (fun l => Z N a b z i (l+1)) (m+1) 0 0 0 =
      (m : ℂ) * DY (m+1) 0 * X 1 0 := by
    have hs : ∀ l < m+1, DU l 0 = 0 := by
      intro l hl
      exact sub_eq_zero.mpr (p86_A_u_agree N a b m ha z j hz l (by omega) (Or.inl (by omega)))
    rw [p86_3i_product_leading DU (fun l => Z N a b z i (l+1))
      (m+1) 0 (m+1) 0 0 hs
      (by intro l hl; omega) (by omega) (by omega) (by omega)]
    have hu := p86_A_u_delta_first N a b m hm ha z j hz hj
    have hx := p86_WZ_agree N a b m ha z i hz 1 (Or.inl (by omega))
    simp [DU, DY, Y, X, hu, hx]
  unfold p86_3b_wedge
  rw [show
    p86_3b_product (U N a b z i) (fun l => Z N a b z j (l+1)) (m+1) 0 0 0 -
    p86_3b_product (U N a b z j) (fun l => Z N a b z i (l+1)) (m+1) 0 0 0 -
    (p86_3b_product (U N (fun _ => 0) b z i) (fun l => Y (l+1)) (m+1) 0 0 0 -
     p86_3b_product (U N (fun _ => 0) b z j) (fun l => X (l+1)) (m+1) 0 0 0) =
    (p86_3b_product (U N a b z i) (fun l => Z N a b z j (l+1)) (m+1) 0 0 0 -
     p86_3b_product (U N (fun _ => 0) b z i) (fun l => Y (l+1)) (m+1) 0 0 0) -
    (p86_3b_product (U N a b z j) (fun l => Z N a b z i (l+1)) (m+1) 0 0 0 -
     p86_3b_product (U N (fun _ => 0) b z j) (fun l => X (l+1)) (m+1) 0 0 0) by ring]
  rw [p86_W_product_sub, p86_W_product_sub]
  change p86_3b_product (D (U N a b z i) (U N (fun _ => 0) b z i))
      (fun l => Z N a b z j (l+1)) (m+1) 0 0 0 +
    p86_3b_product (U N (fun _ => 0) b z i) (fun l => DY (l+1)) (m+1) 0 0 0 -
    (p86_3b_product DU (fun l => Z N a b z i (l+1)) (m+1) 0 0 0 +
      p86_3b_product (U N (fun _ => 0) b z j)
        (fun l t => Z N a b z i (l+1) t - X (l+1) t) (m+1) 0 0 0) = _
  rw [h1, h2, h3, h4]
  change 0 + ((m+1 : ℕ) : ℂ) * X 1 0 * DY (m+1) 0 -
    ((m : ℂ) * DY (m+1) 0 * X 1 0 + 0) = X 1 0 * DY (m+1) 0
  push_cast
  ring

theorem p86_A_critical_derivative (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i j : Fin N) (hz : z.val = 0) (hi : i.val = 1) (hj : j.val = m) :
    iteratedDeriv (m+1) (p86_3b_wedge N a b (p86_G_e0 z) i j 0) 0 =
      (-Complex.I)^(m+2) * (b z : ℂ) * (a j : ℂ) *
        ∏ l : Fin j.val, (b ⟨l.val, by omega⟩ : ℂ) := by
  have hzero : p86_3b_wedge N (fun _ => 0) b (p86_G_e0 z) i j (m+1) 0 = 0 := by
    rw [← p86_3b_wedge_iterated, p86_A_init N z hz]
    exact p86_3i3_wedge_parity N b i j (by omega) (by omega) (m+1) (by omega)
  have hd := p86_A_wedge_delta N a b m hm ha z i j hz hi hj
  rw [hzero, sub_zero] at hd
  rw [p86_3b_wedge_iterated, hd]
  have hx : Z N (fun _ => 0) b z i 1 0 = -Complex.I * (b z : ℂ) := by
    change p86_WZ N (fun _ => 0) b z i 1 0 = _
    rw [p86_WZ_entry N (fun _ => 0) b z i 1]
    simp [p86_D_gen, pow_one, jacobiComplex, jacobiReal, jacobiRealEntry,
      show i ≠ z by intro e; have := congrArg Fin.val e; omega,
      show i.val+1 ≠ z.val by omega, show z.val+1 = i.val by omega]
  have hy : D (Z N a b z j) (Z N (fun _ => 0) b z j) (m+1) 0 =
      (-Complex.I)^(m+1) * (a j : ℂ) * ∏ l : Fin j.val, (b ⟨l.val, by omega⟩ : ℂ) := by
    change p86_WZ N a b z j (m+1) 0 - p86_WZ N (fun _ => 0) b z j (m+1) 0 = _
    rw [p86_WZ_entry N a b z j (m+1), p86_WZ_entry N (fun _ => 0) b z j (m+1),
      ← p86_D_jet_entry N a b z j (m+1), ← p86_D_jet_entry N (fun _ => 0) b z j (m+1)]
    exact p86_D_physical_first_stay N a b m ha z j hz hj
  rw [hx, hy, pow_succ]
  ring

theorem p86_A_physical_coefficient (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j = 0)
    (z i j : Fin N) (hz : z.val = 0) (hi : i.val = 1) (hj : j.val = m) :
    iteratedDeriv (m+1) (fun t : ℝ =>
      krylovGramCoordinate
        (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
        (fun l => -Complex.I *
          p76_centeredEnergy N a b (jacobiState N a b t (p86_G_e0 z)) l) i j) 0 /
      ((m+1).factorial : ℂ) =
      ((-Complex.I)^(m+2) * (b z : ℂ) * (a j : ℂ) *
        ∏ l : Fin j.val, (b ⟨l.val, by omega⟩ : ℂ)) / ((m+1).factorial : ℂ) := by
  have hfun : (fun t : ℝ =>
      krylovGramCoordinate
        (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
        (fun l => -Complex.I *
          p76_centeredEnergy N a b (jacobiState N a b t (p86_G_e0 z)) l) i j) =
      p86_3b_wedge N a b (p86_G_e0 z) i j 0 := by
    funext t
    exact (p86_G_wedge_bridge N a b z hz (ha z (by omega)) i j t).symm
  rw [hfun, p86_A_critical_derivative N a b m hm ha z i j hz hi hj]

#print axioms p86_A_init
#print axioms p86_A_center_zero
#print axioms p86_A_u_support
#print axioms p86_A_u_agree
#print axioms p86_A_u_first
#print axioms p86_A_u_delta_first
#print axioms p86_A_wedge_delta
#print axioms p86_A_critical_derivative
#print axioms p86_A_physical_coefficient

end
end Lanzarini
