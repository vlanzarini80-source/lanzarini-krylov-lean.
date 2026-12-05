import P86_3i1_PhysicalWedgeSupport

namespace Lanzarini
open scoped BigOperators
noncomputable section


private theorem p_add_left (X Y Z : ℕ → ℝ → ℂ) (k i j : ℕ) :
    p86_3b_product (fun l t => X l t + Y l t) Z k i j 0 =
      p86_3b_product X Z k i j 0 + p86_3b_product Y Z k i j 0 := by
  induction k generalizing i j with
  | zero => simp [p86_3b_product, add_mul]
  | succ k ih => simp only [p86_3b_product]; rw [ih, ih]; ring

private theorem p_swap (X Y : ℕ → ℝ → ℂ) (k i j : ℕ) :
    p86_3b_product X Y k i j 0 = p86_3b_product Y X k j i 0 := by
  induction k generalizing i j with
  | zero => simp [p86_3b_product, mul_comm]
  | succ k ih => simp only [p86_3b_product]; rw [ih, ih, add_comm]

private theorem p_add_right (X Y Z : ℕ → ℝ → ℂ) (k i j : ℕ) :
    p86_3b_product X (fun l t => Y l t + Z l t) k i j 0 =
      p86_3b_product X Y k i j 0 + p86_3b_product X Z k i j 0 := by
  rw [p_swap, p_add_left, p_swap Y X, p_swap Z X]

private theorem p_upper (X Y : ℕ → ℝ → ℂ) (a b k i j : ℕ)
    (hx : ∀ l > a, X l 0 = 0) (hy : ∀ l > b, Y l 0 = 0)
    (hk : a+b < k+i+j) : p86_3b_product X Y k i j 0 = 0 := by
  induction k generalizing i j with
  | zero =>
    by_cases h : a < i
    · simp [p86_3b_product, hx i h]
    · simp [p86_3b_product, hy j (by omega)]
  | succ k ih =>
    simp only [p86_3b_product]
    rw [ih (i+1) j (by omega), ih i (j+1) (by omega), add_zero]

private noncomputable def spike (X : ℕ → ℝ → ℂ) (a l : ℕ) (t : ℝ) :=
  if l = a then X l t else 0

private theorem p_lead (X Y : ℕ → ℝ → ℂ) (a b k : ℕ)
    (hx : ∀ l < a, X l 0 = 0) (hy : ∀ l < b, Y l 0 = 0)
    (hk : k = a+b) :
    p86_3b_product X Y k 0 0 0 = (k.choose a : ℂ) * X a 0 * Y b 0 := by
  simpa using p86_3i_product_leading X Y a b k 0 0 hx hy
    (Nat.zero_le _) (Nat.zero_le _) (by omega)

-- Only terms with exactly one factor above its leading support can survive.
private theorem p_gap (X Y : ℕ → ℝ → ℂ) (a b d k : ℕ)
    (hd : 0 < d) (hk : k = a+b+d)
    (hx : ∀ l < a+d, l ≠ a → X l 0 = 0)
    (hy : ∀ l < b+d, l ≠ b → Y l 0 = 0) :
    p86_3b_product X Y k 0 0 0 =
      (k.choose a : ℂ) * X a 0 * Y (b+d) 0 +
      (k.choose (a+d) : ℂ) * X (a+d) 0 * Y b 0 := by
  let SX := spike X a
  let SY := spike Y b
  let TX : ℕ → ℝ → ℂ := fun l t => X l t - SX l t
  let TY : ℕ → ℝ → ℂ := fun l t => Y l t - SY l t
  have hX : X = fun l t => SX l t + TX l t := by funext l t; dsimp [TX]; ring
  have hY : Y = fun l t => SY l t + TY l t := by funext l t; dsimp [TY]; ring
  have tx : ∀ l < a+d, TX l 0 = 0 := by
    intro l hl
    by_cases e : l = a
    · simp [TX, SX, spike, e]
    · simp [TX, SX, spike, e, hx l hl e]
  have ty : ∀ l < b+d, TY l 0 = 0 := by
    intro l hl
    by_cases e : l = b
    · simp [TY, SY, spike, e]
    · simp [TY, SY, spike, e, hy l hl e]
  have ss : p86_3b_product SX SY k 0 0 0 = 0 := by
    apply p_upper _ _ a b
    · intro l hl
      simp [SX, spike, show l ≠ a by omega]
    · intro l hl
      simp [SY, spike, show l ≠ b by omega]
    · omega
  have tt : p86_3b_product TX TY k 0 0 0 = 0 :=
    p86_3g_product_zero TX TY (a+d) (b+d) k 0 0 tx ty (by omega)
  have st := p_lead SX TY a (b+d) k
    (fun l hl => by simp [SX, spike, show l ≠ a by omega]) ty (by omega)
  have ts := p_lead TX SY (a+d) b k tx
    (fun l hl => by simp [SY, spike, show l ≠ b by omega]) (by omega)
  calc
    p86_3b_product X Y k 0 0 0 = p86_3b_product (fun l t => SX l t + TX l t)
        (fun l t => SY l t + TY l t) k 0 0 0 := by
      exact congrArg₂ (fun A B => p86_3b_product A B k 0 0 0) hX hY
    _ = _ := by
      rw [p_add_left, p_add_right, p_add_right, ss, tt, st, ts]
      simp [SX, SY, TX, TY, spike, Nat.ne_of_gt hd]

private abbrev init (N : ℕ) : Fin N → ℂ := fun i => if i.val = 0 then 1 else 0
private abbrev Z (N : ℕ) (b : Fin N → ℝ) (i : Fin N) := p86_3h_z N b i
private abbrev C (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :=
  p86_3b_center N (fun _ => 0) b (init N) i
private abbrev U (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :=
  p86_3b_u N (fun _ => 0) b (init N) i
private abbrev E (N : ℕ) (b : Fin N → ℝ) := p86_3c_edge N b
private abbrev B (N : ℕ) (b : Fin N → ℝ) := p86_3c_B (E N b)
private abbrev S (N : ℕ) (b : Fin N → ℝ) := p86_3c_S (E N b)

private theorem k_bridge (N : ℕ) (b : Fin N → ℝ) (k : ℕ) :
    p86_1_K N (fun _ => 0) b (init N) k 0 = iteratedDeriv k (p86_3h_K N b) 0 := by
  unfold p86_3h_K
  rw [p85_2_moment_iteratedDeriv]
  rfl

private theorem center_zero (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    C N b i 0 0 = (i.val : ℂ) := by
  unfold C p86_3b_center
  rw [k_bridge, p86_3h_K_zero]
  simp

private theorem center_one (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    C N b i 1 0 = 0 := by
  unfold C p86_3b_center
  rw [k_bridge, p86_3h_K_first]
  simp

private theorem center_two (N : ℕ) (b : Fin N → ℝ) (i : Fin N) (hn : 2 ≤ N) :
    C N b i 2 0 = -2 * (E N b 0 : ℂ)^2 := by
  unfold C p86_3b_center
  rw [k_bridge, p86_3h_K_second N b hn]
  push_cast; norm_num

private theorem z_below (N : ℕ) (b : Fin N → ℝ) (i : Fin N) (k : ℕ) (hk : k < i.val) :
    Z N b i k 0 = 0 := p86_3h_z_zero N b i k hk

private theorem z_next (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    Z N b i (i.val+1) 0 = 0 := by
  change p85_2_z N (fun _ => 0) b (init N) i (i.val+1) 0 = 0
  rw [p86_3g_state_tower, p86_3d_next_zero]

private theorem z_first (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    Z N b i i.val 0 = (-Complex.I)^i.val * (B N b i.val : ℂ) := by
  change p85_2_z N (fun _ => 0) b (init N) i i.val 0 = _
  rw [p86_3g_state_tower, p86_3d_first]

private theorem z_second (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    Z N b i (i.val+2) 0 =
      (-Complex.I)^i.val * (-(B N b i.val : ℂ) * (S N b (i.val+1) : ℂ)) := by
  change p85_2_z N (fun _ => 0) b (init N) i (i.val+2) 0 = _
  rw [p86_3g_state_tower, p86_3d_second]
  push_cast; rfl

private theorem u_first (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    U N b i i.val 0 = (i.val : ℂ) * Z N b i i.val 0 := by
  change p86_3b_product (C N b i) (Z N b i) i.val 0 0 0 = _
  rw [p_lead _ _ 0 i.val i.val (by intro l hl; omega) (z_below N b i) (by omega), center_zero]
  simp

private theorem u_next (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    U N b i (i.val+1) 0 = 0 := by
  change p86_3b_product (C N b i) (Z N b i) (i.val+1) 0 0 0 = _
  rw [p_gap _ _ 0 i.val 1 (i.val+1) (by omega) (by omega)
    (by intro l hl hne; omega) (fun l hl _ => z_below N b i l (by omega))]
  simp [center_one, z_next]

private theorem u_second (N : ℕ) (b : Fin N → ℝ) (i : Fin N) (hn : 2 ≤ N) :
    U N b i (i.val+2) 0 = (i.val : ℂ) * Z N b i (i.val+2) 0 -
      ((i.val+2).choose 2 : ℂ) * (2 * (E N b 0 : ℂ)^2) * Z N b i i.val 0 := by
  change p86_3b_product (C N b i) (Z N b i) (i.val+2) 0 0 0 = _
  have hx : ∀ l < 0+2, l ≠ 0 → C N b i l 0 = 0 := by
    intro l hl hne
    have e : l = 1 := by omega
    rw [e, center_one]
  have hy : ∀ l < i.val+2, l ≠ i.val → Z N b i l 0 = 0 := by
    intro l hl hne
    by_cases h : l < i.val
    · exact z_below N b i l h
    · have e : l = i.val+1 := by omega
      rw [e, z_next]
  rw [p_gap _ _ 0 i.val 2 (i.val+2) (by omega) (by omega) hx hy, center_zero, center_two N b i hn]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add]
  ring

abbrev p86_3i2_wedge (N : ℕ) (b : Fin N → ℝ) (i j : Fin N) :=
  p86_3b_wedge N (fun _ => 0) b (init N) i j

private theorem u_gap (N : ℕ) (b : Fin N → ℝ) (i : Fin N) (d : ℕ) (hd : d ≤ 2) :
    ∀ l < i.val+d, l ≠ i.val → U N b i l 0 = 0 := by
  intro l hl hne
  by_cases h : l < i.val
  · exact p86_3i1_u_support N b i l h
  · have e : l = i.val+1 := by omega
    rw [e, u_next]

private theorem shifted_gap (N : ℕ) (b : Fin N → ℝ) (j : Fin N) (hj : 0 < j.val)
    (d : ℕ) (hd : d ≤ 2) :
    ∀ l < (j.val-1)+d, l ≠ j.val-1 → Z N b j (l+1) 0 = 0 := by
  intro l hl hne
  by_cases h : l+1 < j.val
  · exact z_below N b j (l+1) h
  · have e : l+1 = j.val+1 := by omega
    rw [e, z_next]

theorem p86_3i2_below_critical (N : ℕ) (b : Fin N → ℝ) (i j : Fin N)
    (hi : i.val = 1) (hj : 0 < j.val) (k : ℕ) (hk : k < j.val+2) :
    iteratedDeriv k (p86_3i2_wedge N b i j 0) 0 = 0 := by
  by_cases hs : k < j.val
  · exact p86_3i1_physical_wedge_support N b i j k (by omega) hj (by omega)
  have e₁ : i.val-1 = 0 := by omega
  have e₂ : j.val-1+1 = j.val := by omega
  simp only [p86_3i2_wedge, p86_3b_wedge_iterated]
  change p86_3b_product (U N b i) (fun l => Z N b j (l+1)) k 0 0 0 -
    p86_3b_product (U N b j) (fun l => Z N b i (l+1)) k 0 0 0 = 0
  rw [p_swap (U N b j)]
  rcases (show k = j.val ∨ k = j.val+1 by omega) with e | e
  · subst k
    have hui := u_first N b i
    have huj := u_first N b j
    unfold U at hui huj
    rw [p_lead _ _ i.val (j.val-1) j.val (p86_3i1_u_support N b i)
        (fun l hl => z_below N b j (l+1) (by omega)) (by omega),
      p_lead _ _ (i.val-1) j.val j.val
        (fun l hl => z_below N b i (l+1) (by omega)) (p86_3i1_u_support N b j) (by omega),
      hui, huj, e₁, e₂, hi]
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add]
    ring
  · subst k
    rw [p_gap _ _ i.val (j.val-1) 1 (j.val+1) (by omega) (by omega)
        (u_gap N b i 1 (by omega)) (shifted_gap N b j hj 1 (by omega)),
      p_gap _ _ (i.val-1) j.val 1 (j.val+1) (by omega) (by omega)
        (shifted_gap N b i (by omega) 1 (by omega)) (u_gap N b j 1 (by omega)),
      e₂, show i.val-1+1+1 = i.val+1 by omega, z_next, z_next, u_next, u_next]
    ring

private theorem choose_two_real (n : ℕ) :
    ((n+2).choose 2 : ℝ) = ((n:ℝ)+2)*((n:ℝ)+1)/2 := by
  have h := Nat.choose_succ_right_eq (n+2) 1
  rw [Nat.choose_one_right, show n+2-1 = n+1 by omega] at h
  have hc : ((n+2).choose 2 : ℝ) * 2 = ((n+2 : ℕ) : ℝ) * ((n+1 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  linear_combination (1/2 : ℝ)*hc

private theorem choose_three_real (n : ℕ) :
    ((n+2).choose 3 : ℝ) = ((n:ℝ)+2)*((n:ℝ)+1)*(n:ℝ)/6 := by
  have h := Nat.choose_succ_right_eq (n+2) 2
  rw [show n+2-2 = n by omega] at h
  have hc : ((n+2).choose 3 : ℝ) * 3 = ((n+2).choose 2 : ℝ) * (n:ℝ) := by
    exact_mod_cast h
  rw [choose_two_real] at hc
  linear_combination (1/3 : ℝ)*hc

private theorem choose_two_complex (n : ℕ) :
    ((n+2).choose 2 : ℂ) = ((n:ℂ)+2)*((n:ℂ)+1)/2 := by
  simpa using congrArg Complex.ofReal (choose_two_real n)

private theorem choose_three_complex (n : ℕ) :
    ((n+2).choose 3 : ℂ) = ((n:ℂ)+2)*((n:ℂ)+1)*(n:ℂ)/6 := by
  simpa using congrArg Complex.ofReal (choose_three_real n)

private theorem prod_B_one (N : ℕ) (b : Fin N → ℝ) :
    B N b 1 = E N b 0 := by simp [B, p86_3c_B]

-- The physical derivative before the quadratic-prefix cancellation.
theorem p86_3i2_critical_raw (N : ℕ) (b : Fin N → ℝ) (i j : Fin N)
    (hi : i.val = 1) (hj : 0 < j.val) :
    iteratedDeriv (j.val+2) (p86_3i2_wedge N b i j 0) 0 =
      (-Complex.I)^(j.val+1) * (E N b 0 : ℂ) * (B N b j.val : ℂ) *
        (-2 * (S N b (j.val+1) : ℂ) +
          (j.val : ℂ)*((j.val : ℂ)+1)*((j.val : ℂ)+2)*(S N b 2 : ℂ)/3 +
          (1-(j.val : ℂ))*((j.val : ℂ)+1)*((j.val : ℂ)+2)*(E N b 0 : ℂ)^2) := by
  have hn : 2 ≤ N := by have := i.isLt; omega
  have ei : i.val-1+1 = i.val := by omega
  have ej : j.val-1+1 = j.val := by omega
  have ei' : i.val-1+2+1 = i.val+2 := by omega
  have ej' : j.val-1+2+1 = j.val+2 := by omega
  simp only [p86_3i2_wedge, p86_3b_wedge_iterated]
  change p86_3b_product (U N b i) (fun l => Z N b j (l+1)) (j.val+2) 0 0 0 -
    p86_3b_product (U N b j) (fun l => Z N b i (l+1)) (j.val+2) 0 0 0 = _
  rw [p_swap (U N b j),
    p_gap _ _ i.val (j.val-1) 2 (j.val+2) (by omega) (by omega)
        (u_gap N b i 2 (by omega)) (shifted_gap N b j hj 2 (by omega)),
    p_gap _ _ (i.val-1) j.val 2 (j.val+2) (by omega) (by omega)
        (shifted_gap N b i (by omega) 2 (by omega)) (u_gap N b j 2 (by omega)),
    ei, ej, ei', ej', u_first, u_first, u_second N b i hn, u_second N b j hn]
  rw [z_first N b i, z_first N b j, z_second N b i, z_second N b j]
  simp only [hi, Nat.reduceAdd, Nat.sub_self, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, one_mul, pow_one, prod_B_one, choose_two_complex, choose_three_complex]
  push_cast
  rw [show (-Complex.I)^(j.val+1) = (-Complex.I)^j.val * (-Complex.I) from pow_succ _ _]
  norm_num [show (3:ℕ).choose 2 = 3 by decide]; ring

-- Equations (9)–(10), with the derivative divided by its factorial.
theorem p86_3i2_eq9_10 (N : ℕ) (b : Fin N → ℝ) (i j : Fin N)
    (hi : i.val = 1) (hj : 0 < j.val) :
    iteratedDeriv (j.val+2) (p86_3i2_wedge N b i j 0) 0 / ((j.val+2).factorial : ℂ) =
      (-Complex.I)^(j.val+1) * (E N b 0 : ℂ) * (B N b j.val : ℂ) *
        (-(3*(E N b 0 : ℂ)^2*(j.val : ℂ)^3 +
            6*(E N b 0 : ℂ)^2*(j.val : ℂ)^2 -
            3*(E N b 0 : ℂ)^2*(j.val : ℂ) - 6*(E N b 0 : ℂ)^2 -
            (S N b 2 : ℂ)*(j.val : ℂ)^3 - 3*(S N b 2 : ℂ)*(j.val : ℂ)^2 -
            2*(S N b 2 : ℂ)*(j.val : ℂ) + 6*(S N b (j.val+1) : ℂ))/3) /
          ((j.val+2).factorial : ℂ) := by
  rw [p86_3i2_critical_raw N b i j hi hj]
  congr 1
  ring

-- The physical squared edge sequence in the paper is one-based.
def p86_3i2_c (N : ℕ) (b : Fin N → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => E N b j ^ 2

def p86_3i2_omega (N : ℕ) (b : Fin N → ℝ) (r : ℕ) : ℝ :=
  p86_3_diff (p86_3_diff (p86_3_diff (p86_3i2_c N b))) r

theorem p86_3i2_c_terminal (N : ℕ) (b : Fin N → ℝ) (j : ℕ) (h : N ≤ j+1) :
    p86_3i2_c N b (j+1) = 0 := by
  change p86_3c_edge N b j ^ 2 = 0
  rw [p86_3c_terminal N b j h]
  norm_num

private theorem paper_sum (N : ℕ) (b : Fin N → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), p86_3i2_c N b j) = S N b n := by
  induction n with
  | zero => simp [p86_3i2_c, S, p86_3c_S]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change S N b n + E N b n ^ 2 = S N b (n+1)
    simp [S, p86_3c_S, Finset.sum_range_succ]

private theorem defect_polynomial (c : ℕ → ℝ) (r : ℕ) (h0 : c 0 = 0)
    (h : ∀ j < r, p86_3_diff (p86_3_diff (p86_3_diff c)) j = 0) :
    -2 * (∑ j ∈ Finset.range (r+4), c j) +
      ((r:ℝ)+2)*((r:ℝ)+3)*((r:ℝ)+4)*(c 1+c 2)/3 +
      (1-((r:ℝ)+2))*((r:ℝ)+3)*((r:ℝ)+4)*c 1 =
      -2 * p86_3_diff (p86_3_diff (p86_3_diff c)) r := by
  let A : ℝ := (c 2-2*c 1)/2
  let Bq : ℝ := (4*c 1-c 2)/2
  have h0' : c 0 = p86_3e_q A Bq 0 := by simp [p86_3e_q, h0]
  have h1 : c 1 = p86_3e_q A Bq 1 := by norm_num [A, Bq, p86_3e_q]; ring
  have h2 : c 2 = p86_3e_q A Bq 2 := by norm_num [A, Bq, p86_3e_q]; ring
  have hpre : (∑ j ∈ Finset.range (r+3), c j) =
      ∑ j ∈ Finset.range (r+3), p86_3e_q A Bq j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases hjr : j ≤ r
    · exact (p86_3e_prefix c A Bq j h0' h1 h2 (fun k hk => h k (by omega))).1
    · have hp := p86_3e_prefix c A Bq r h0' h1 h2 h
      rcases (show j = r+1 ∨ j = r+2 by omega) with e | e
      · rw [e]; exact hp.2.1
      · rw [e]; exact hp.2.2
  have hd := p86_3e_next_defect c A Bq r h0' h1 h2 h
  have H (f : ℕ → ℝ) : (∑ j ∈ Finset.range (r+4), f j) =
      (∑ j ∈ Finset.range (r+3), f j) + f (r+3) :=
    Finset.sum_range_succ f (r+3)
  have hsum : (∑ j ∈ Finset.range (r+4), c j) =
      (∑ j ∈ Finset.range (r+4), p86_3e_q A Bq j) +
        p86_3_diff (p86_3_diff (p86_3_diff c)) r := by
    rw [H c, H (p86_3e_q A Bq), hpre]
    linarith
  have hg1 : c 1 = A+Bq := by dsimp [A,Bq]; ring
  have hg2 : c 2 = 4*A+2*Bq := by dsimp [A,Bq]; ring
  have hqsum := p86_3e_q_sum A Bq (r+3)
  rw [hsum, hg1, hg2]
  push_cast at hqsum ⊢
  linear_combination (-1/3 : ℝ) * hqsum

private theorem S_two (N : ℕ) (b : Fin N → ℝ) :
    S N b 2 = p86_3i2_c N b 1 + p86_3i2_c N b 2 := by
  simp [S, p86_3c_S, p86_3i2_c, Finset.sum_range_succ]

private theorem defect_complex (N : ℕ) (b : Fin N → ℝ) (r : ℕ)
    (h : ∀ j < r, p86_3i2_omega N b j = 0) :
    -2 * (S N b (r+3) : ℂ) +
      ((r:ℂ)+2)*((r:ℂ)+3)*((r:ℂ)+4)*(S N b 2 : ℂ)/3 +
      (1-((r:ℂ)+2))*((r:ℂ)+3)*((r:ℂ)+4)*(E N b 0 : ℂ)^2 =
      -2 * (p86_3i2_omega N b r : ℂ) := by
  have hreal := defect_polynomial (p86_3i2_c N b) r rfl h
  have hs : (∑ j ∈ Finset.range (r+4), p86_3i2_c N b j) = S N b (r+3) :=
    paper_sum N b (r+3)
  rw [hs, ← S_two] at hreal
  change _ = -2 * (p86_3i2_omega N b r) at hreal
  change -2 * S N b (r+3) + ((r:ℝ)+2)*((r:ℝ)+3)*((r:ℝ)+4)*S N b 2/3 +
    (1-((r:ℝ)+2))*((r:ℝ)+3)*((r:ℝ)+4)*(E N b 0)^2 = _ at hreal
  simpa using congrArg Complex.ofReal hreal

theorem p86_3i2_critical_derivative (N : ℕ) (b : Fin N → ℝ) (i j : Fin N) (r : ℕ)
    (hi : i.val = 1) (hj : j.val = r+2)
    (h : ∀ l < r, p86_3i2_omega N b l = 0) :
    iteratedDeriv (r+4) (p86_3i2_wedge N b i j 0) 0 =
      (-Complex.I)^(r+3) * (-2 * (E N b 0 : ℂ) * (B N b (r+2) : ℂ) *
        (p86_3i2_omega N b r : ℂ)) := by
  have hr := p86_3i2_critical_raw N b i j hi (by omega)
  rw [hj] at hr
  push_cast at hr
  have hd := defect_complex N b r h
  rw [show (r:ℂ)+2+1 = (r:ℂ)+3 by ring, show (r:ℂ)+2+2 = (r:ℂ)+4 by ring, hd] at hr
  exact hr.trans (by ring)

theorem p86_3i2_critical_coefficient (N : ℕ) (b : Fin N → ℝ) (i j : Fin N) (r : ℕ)
    (hi : i.val = 1) (hj : j.val = r+2)
    (h : ∀ l < r, p86_3i2_omega N b l = 0) :
    iteratedDeriv (r+4) (p86_3i2_wedge N b i j 0) 0 / ((r+4).factorial : ℂ) =
      (-Complex.I)^(r+3) * (-2 * (E N b 0 : ℂ) * (B N b (r+2) : ℂ) *
        (p86_3i2_omega N b r : ℂ)) / ((r+4).factorial : ℂ) := by
  rw [p86_3i2_critical_derivative N b i j r hi hj h]

#print axioms p86_3i2_below_critical
#print axioms p86_3i2_critical_raw
#print axioms p86_3i2_eq9_10
#print axioms p86_3i2_c_terminal
#print axioms p86_3i2_critical_derivative
#print axioms p86_3i2_critical_coefficient

end
end Lanzarini
