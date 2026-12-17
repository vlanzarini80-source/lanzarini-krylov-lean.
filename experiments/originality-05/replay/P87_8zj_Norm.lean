import P87_8zi_Noise
namespace Lanzarini
noncomputable section

-- Weighted maximum of the even Taylor data (the j-th coordinate
-- is the coefficient of order 2*j). Only coordinates 1,...,m occur.
def p878zj_norm (wK wQ x y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => max (p878zj_norm wK wQ x y m)
      (max (wK (m+1)*|x (m+1)|) (wQ (m+1)*|y (m+1)|))

theorem p878zj_norm_nonneg (wK wQ x y : ℕ → ℝ) (m : ℕ) :
    0 ≤ p878zj_norm wK wQ x y m := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih.trans (le_max_left _ _)

-- Exact finite characterization of the weighted norm ball.
theorem p878zj_norm_le_iff (wK wQ x y : ℕ → ℝ) (m : ℕ) (e : ℝ) :
    p878zj_norm wK wQ x y m ≤ e ↔
      0 ≤ e ∧ (∀ j, 1 ≤ j → j ≤ m → wK j*|x j| ≤ e) ∧
        (∀ j, 1 ≤ j → j ≤ m → wQ j*|y j| ≤ e) := by
  induction m with
  | zero =>
    constructor
    · intro he
      exact ⟨he,fun j hj hjm => by omega,fun j hj hjm => by omega⟩
    · intro h; exact h.1
  | succ m ih =>
    rw [p878zj_norm,max_le_iff,max_le_iff,ih]
    constructor
    · rintro ⟨⟨he,hK,hQ⟩,hk,hq⟩
      refine ⟨he,?_,?_⟩
      · intro j hj hjm
        by_cases h : j=m+1
        · simpa [h] using hk
        · exact hK j hj (by omega)
      · intro j hj hjm
        by_cases h : j=m+1
        · simpa [h] using hq
        · exact hQ j hj (by omega)
    · rintro ⟨he,hK,hQ⟩
      exact ⟨⟨he,fun j hj hjm => hK j hj (by omega),fun j hj hjm => hQ j hj (by omega)⟩,
        hK _ (by omega) le_rfl,hQ _ (by omega) le_rfl⟩

theorem p878zj_norm_zero_iff (wK wQ x y : ℕ → ℝ) (m : ℕ)
    (hK : ∀ j, 1 ≤ j → j ≤ m → 0 < wK j)
    (hQ : ∀ j, 1 ≤ j → j ≤ m → 0 < wQ j) :
    p878zj_norm wK wQ x y m=0 ↔
      (∀ j, 1 ≤ j → j ≤ m → x j=0) ∧ (∀ j, 1 ≤ j → j ≤ m → y j=0) := by
  constructor
  · intro h
    obtain ⟨_,hk,hq⟩ := (p878zj_norm_le_iff wK wQ x y m 0).mp h.le
    constructor
    · intro j hj hjm
      have hh := hk j hj hjm
      exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh (hK j hj hjm)) (abs_nonneg _))
    · intro j hj hjm
      have hh := hq j hj hjm
      exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh (hQ j hj hjm)) (abs_nonneg _))
  · rintro ⟨hx,hy⟩
    apply le_antisymm _ (p878zj_norm_nonneg wK wQ x y m)
    apply (p878zj_norm_le_iff wK wQ x y m 0).mpr
    exact ⟨le_rfl,fun j hj hmj => by simp [hx j hj hmj],fun j hj hmj => by simp [hy j hj hmj]⟩

theorem p878zj_norm_homogeneous (wK wQ x y : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    p878zj_norm wK wQ (fun j => t*x j) (fun j => t*y j) m =
      |t| *p878zj_norm wK wQ x y m := by
  induction m with
  | zero => simp [p878zj_norm]
  | succ m ih =>
    rw [p878zj_norm,p878zj_norm,ih]
    simp only [abs_mul]
    rw [show wK (m+1)*(|t| *|x (m+1)|)= |t| *(wK (m+1)*|x (m+1)|) by ring]
    rw [show wQ (m+1)*(|t| *|y (m+1)|)= |t| *(wQ (m+1)*|y (m+1)|) by ring]
    rw [←mul_max_of_nonneg _ _ (abs_nonneg t),←mul_max_of_nonneg _ _ (abs_nonneg t)]

theorem p878zj_norm_triangle (wK wQ x y u v : ℕ → ℝ) (m : ℕ)
    (hK : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ wK j)
    (hQ : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ wQ j) :
    p878zj_norm wK wQ (fun j => x j+u j) (fun j => y j+v j) m ≤
      p878zj_norm wK wQ x y m+p878zj_norm wK wQ u v m := by
  let E := p878zj_norm wK wQ x y m
  let F := p878zj_norm wK wQ u v m
  obtain ⟨hE,hEK,hEQ⟩ := (p878zj_norm_le_iff wK wQ x y m E).mp le_rfl
  obtain ⟨hF,hFK,hFQ⟩ := (p878zj_norm_le_iff wK wQ u v m F).mp le_rfl
  apply (p878zj_norm_le_iff wK wQ _ _ m (E+F)).mpr
  refine ⟨add_nonneg hE hF,?_,?_⟩
  · intro j hj hjm
    calc
      _ ≤ wK j*(|x j|+|u j|) := mul_le_mul_of_nonneg_left (abs_add_le ..) (hK j hj hjm)
      _ = wK j*|x j|+wK j*|u j| := by ring
      _ ≤ E+F := add_le_add (hEK j hj hjm) (hFK j hj hjm)
  · intro j hj hjm
    calc
      _ ≤ wQ j*(|y j|+|v j|) := mul_le_mul_of_nonneg_left (abs_add_le ..) (hQ j hj hjm)
      _ = wQ j*|y j|+wQ j*|v j| := by ring
      _ ≤ E+F := add_le_add (hEQ j hj hjm) (hFQ j hj hjm)

-- Independent scalar-channel and number-channel Taylor differences.
def p878zj_distance {N : ℕ} (a c b d : Fin N → ℝ) (z : Fin N)
    (wK wQ : ℕ → ℝ) (m : ℕ) : ℝ :=
  p878zj_norm wK wQ
    (fun j => p878zd_Kcoeff N a b z (2*j)-p878zd_Kcoeff N c d z (2*j))
    (fun j => p878za_scalarTaylorCoefficient N a b z (2*j)-p878za_scalarTaylorCoefficient N c d z (2*j)) m

theorem p878zj_distance_nonneg {N : ℕ} (a c b d : Fin N → ℝ) (z : Fin N)
    (wK wQ : ℕ → ℝ) (m : ℕ) : 0 ≤ p878zj_distance a c b d z wK wQ m :=
  p878zj_norm_nonneg _ _ _ _ _

#print axioms p878zj_norm_nonneg
#print axioms p878zj_norm_le_iff
#print axioms p878zj_norm_zero_iff
#print axioms p878zj_norm_homogeneous
#print axioms p878zj_norm_triangle
#print axioms p878zj_distance_nonneg
end
end Lanzarini
