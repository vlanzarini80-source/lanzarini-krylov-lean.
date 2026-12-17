import P87_8zo_Normalized
namespace Lanzarini
noncomputable section
open scoped BigOperators

def p878zo_edgeK (a b c d : ℕ → ℝ) (j r : ℕ) : ℝ :=
  p878zl_dataK (p878zo_hybrid a c j) (p878zo_hybrid b d (j+1))
    (p878zo_hybrid a c j) (p878zo_hybrid b d j) r
def p878zo_diagK (a b c d : ℕ → ℝ) (j r : ℕ) : ℝ :=
  p878zl_dataK (p878zo_hybrid a c (j+1)) (p878zo_hybrid b d (j+1))
    (p878zo_hybrid a c j) (p878zo_hybrid b d (j+1)) r

theorem p878zo_splitK (a b c d : ℕ → ℝ) (j r : ℕ) :
    p878zo_incK a b c d j r = p878zo_diagK a b c d j r+p878zo_edgeK a b c d j r := by
  unfold p878zo_incK p878zo_diagK p878zo_edgeK p878zl_dataK
  ring

theorem p878zo_diagK_zero_top (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (hm : 1 ≤ m) :
    p878zo_diagK a b c d m (2*m)=0 := by
  let M := 2*m+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a' := p878zo_hybrid a c (m+1)
  let c' := p878zo_hybrid a c m
  let b' := p878zo_hybrid b d (m+1)
  let u : Fin M := ⟨m,by dsimp [M]; omega⟩
  have ha' := p878zo_hybrid_admissible A β a b c d ha hc (m+1) (m+1)
  have hc' := p878zo_hybrid_admissible A β a b c d ha hc m (m+1)
  obtain ⟨hk,hq⟩ := p878zl_cut A β hA hβ a' b' ha' M z rfl (2*m) (by dsimp [M]; omega)
  obtain ⟨hk',hq'⟩ := p878zl_cut A β hA hβ c' b' hc' M z rfl (2*m) (by dsimp [M]; omega)
  have hh := p878zd_K_leading_prod (fun i : Fin M => a' i.val) (fun i : Fin M => c' i.val)
    (p878_finB M b') (p878_finB M b') m hm
    (fun i hi => by simp [a',c',p878zo_hybrid,hi,show i.val < m+1 by omega])
    (fun i _ => rfl) z u rfl rfl
  unfold p878zo_diagK p878zl_dataK
  change p878ze_KCoeff a' b' (2*m)-p878ze_KCoeff c' b' (2*m)=0
  rw [hk,hk']
  simpa using hh

-- Each entry is an exact divided difference along a one-coordinate
-- segment. It is not identified with a derivative at a single point.
def p878zo_secant (u v : ℝ) : ℝ := if v=0 then 0 else u/v
theorem p878zo_secant_exact (u v : ℝ) (h : v=0 → u=0) :
    p878zo_secant u v*v=u := by
  by_cases hv : v=0
  · simp [p878zo_secant,hv,h hv]
  · simp [p878zo_secant,hv]

theorem p878zo_secant_bound (u v L : ℝ) (hL : 0 ≤ L) (h : |u| ≤ L*|v|) :
    |p878zo_secant u v| ≤ L := by
  by_cases hv : v=0
  · simp [p878zo_secant,hv,hL]
  · unfold p878zo_secant
    rw [if_neg hv,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hv)).mpr h

theorem p878zo_inc_individual_bounds (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (j r : ℕ) :
    (|p878zo_diagK a b c d j r| ≤ p878zi_FK A r*|a j-c j| ∧
     |p878zo_diagQ a b c d j r| ≤ p878zi_FQ A r*|a j-c j|) ∧
    (|p878zo_edgeK a b c d j r| ≤ p878zi_FK A r*|b j-d j| ∧
     |p878zo_edgeQ a b c d j r| ≤ p878zi_FQ A r*|b j-d j|) := by
  constructor
  · exact p878zn_semi_lipschitz A β hA hβ _ _ _ _
      (p878zo_hybrid_admissible A β a b c d ha hc (j+1) (j+1))
      (p878zo_hybrid_admissible A β a b c d ha hc j (j+1))
      _ (abs_nonneg _) (fun n => p878zo_hybrid_step_bound a c j n) (fun n => by simp [abs_nonneg]) r
  · exact p878zn_semi_lipschitz A β hA hβ _ _ _ _
      (p878zo_hybrid_admissible A β a b c d ha hc j (j+1))
      (p878zo_hybrid_admissible A β a b c d ha hc j j)
      _ (abs_nonneg _) (fun n => by simp [abs_nonneg]) (fun n => p878zo_hybrid_step_bound b d j n) r

def p878zo_JKa (a b c d : ℕ → ℝ) (m j : ℕ) : ℝ :=
  p878zo_normFactor m*p878zo_secant (p878zo_diagK a b c d j (2*m)) (a j-c j)
def p878zo_JKb (a b c d : ℕ → ℝ) (m j : ℕ) : ℝ :=
  p878zo_normFactor m*p878zo_secant (p878zo_edgeK a b c d j (2*m)) (b j-d j)
def p878zo_JQa (a b c d : ℕ → ℝ) (m j : ℕ) : ℝ :=
  p878zo_normFactor m*p878zo_secant (p878zo_diagQ a b c d j (2*m)) (a j-c j)
def p878zo_JQb (a b c d : ℕ → ℝ) (m j : ℕ) : ℝ :=
  p878zo_normFactor m*p878zo_secant (p878zo_edgeQ a b c d j (2*m)) (b j-d j)

theorem p878zo_secant_times_delta (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (m j : ℕ) :
    (p878zo_JKa a b c d m j*(a j-c j)=p878zo_normFactor m*p878zo_diagK a b c d j (2*m) ∧
    p878zo_JKb a b c d m j*(b j-d j)=p878zo_normFactor m*p878zo_edgeK a b c d j (2*m)) ∧
    (p878zo_JQa a b c d m j*(a j-c j)=p878zo_normFactor m*p878zo_diagQ a b c d j (2*m) ∧
    p878zo_JQb a b c d m j*(b j-d j)=p878zo_normFactor m*p878zo_edgeQ a b c d j (2*m)) := by
  obtain ⟨⟨hka,hqa⟩,⟨hkb,hqb⟩⟩ := p878zo_inc_individual_bounds A β hA hβ a b c d ha hc j (2*m)
  have hh (u v L : ℝ) (h : |u| ≤ L*|v|) : v=0 → u=0 := by
    intro hv
    rw [hv,abs_zero,mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  unfold p878zo_JKa p878zo_JKb p878zo_JQa p878zo_JQb
  exact ⟨⟨by rw [mul_assoc,p878zo_secant_exact _ _ (hh _ _ _ hka)],
          by rw [mul_assoc,p878zo_secant_exact _ _ (hh _ _ _ hkb)]⟩,
         ⟨by rw [mul_assoc,p878zo_secant_exact _ _ (hh _ _ _ hqa)],
          by rw [mul_assoc,p878zo_secant_exact _ _ (hh _ _ _ hqb)]⟩⟩

-- A genuine normalized triangular secant representation, retaining signs.
theorem p878zo_signed_row (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (m : ℕ) :
    p878zo_normFactor m*p878zl_dataK a b c d (2*m) =
      ∑ j ∈ Finset.range (m+1), (p878zo_JKa a b c d m j*(a j-c j)+p878zo_JKb a b c d m j*(b j-d j)) ∧
    p878zo_normFactor m*p878zl_dataQ a b c d (2*m) =
      ∑ j ∈ Finset.range (m+1), (p878zo_JQa a b c d m j*(a j-c j)+p878zo_JQb a b c d m j*(b j-d j)) := by
  obtain ⟨hk,hq⟩ := p878zo_even_telescope A β hA hβ a b c d ha hc m
  constructor
  · rw [hk,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨⟨hka,hkb⟩,_⟩ := p878zo_secant_times_delta A β hA hβ a b c d ha hc m j
    rw [hka,hkb,p878zo_splitK,mul_add]
  · rw [hq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨_,⟨hqa,hqb⟩⟩ := p878zo_secant_times_delta A β hA hβ a b c d ha hc m j
    rw [hqa,hqb,p878zo_splitQ,mul_add]

theorem p878zo_JKa_top_zero (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) (hm : 1 ≤ m) :
    p878zo_JKa a b c d m m=0 := by
  unfold p878zo_JKa p878zo_secant
  rw [p878zo_diagK_zero_top A β hA hβ a b c d ha hc m hm]
  split <;> simp
end
end Lanzarini
