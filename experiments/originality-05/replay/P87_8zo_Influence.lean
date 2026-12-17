import P87_8zn_Consequences
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology
open Filter

-- Each hybrid replaces exactly the physical coordinates through depth j;
-- b(0) is immaterial and is selected with the same convention.
def p878zo_hybrid (a c : ℕ → ℝ) (j : ℕ) (n : ℕ) : ℝ :=
  if n < j then a n else c n

theorem p878zo_hybrid_admissible (A β : ℝ) (a b c d : ℕ → ℝ)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (j k : ℕ) :
    p878zl_admissible A β (p878zo_hybrid a c j) (p878zo_hybrid b d k) := by
  refine ⟨?_,?_,?_⟩
  · by_cases h : 0 < j <;> simp [p878zo_hybrid,h,ha.1,hc.1]
  · intro n
    by_cases h : n < j <;> simp [p878zo_hybrid,h,ha.2.1,hc.2.1]
  · intro n
    by_cases h : n < k <;> simp [p878zo_hybrid,h,ha.2.2,hc.2.2]

theorem p878zo_hybrid_step (a c : ℕ → ℝ) (j n : ℕ) :
    p878zo_hybrid a c (j+1) n-p878zo_hybrid a c j n =
    if n=j then a n-c n else 0 := by
  by_cases hn : n=j
  · subst n; simp [p878zo_hybrid]
  · by_cases h : n < j
    · simp [p878zo_hybrid,h,show n < j+1 by omega,hn]
    · simp [p878zo_hybrid,h,show ¬ n < j+1 by omega,hn]

def p878zo_depthErr (a b c d : ℕ → ℝ) (j : ℕ) : ℝ :=
  max |a j-c j| |b j-d j|

theorem p878zo_hybrid_step_bound (a c : ℕ → ℝ) (j n : ℕ) :
    |p878zo_hybrid a c (j+1) n-p878zo_hybrid a c j n| ≤ |a j-c j| := by
  rw [p878zo_hybrid_step]
  by_cases hn : n=j
  · simp [hn]
  · simp [hn,abs_nonneg]

-- Signed increments of the physical map. They are exact finite differences,
-- not estimates of derivatives from floating-point samples.
def p878zo_incK (a b c d : ℕ → ℝ) (j r : ℕ) : ℝ :=
  p878zl_dataK (p878zo_hybrid a c (j+1)) (p878zo_hybrid b d (j+1))
    (p878zo_hybrid a c j) (p878zo_hybrid b d j) r
def p878zo_incQ (a b c d : ℕ → ℝ) (j r : ℕ) : ℝ :=
  p878zl_dataQ (p878zo_hybrid a c (j+1)) (p878zo_hybrid b d (j+1))
    (p878zo_hybrid a c j) (p878zo_hybrid b d j) r

-- Incoming edge b_j may contribute already at degree 2j. Earlier degrees
-- vanish for both K and Q when n<j and edges through j-1 agree.
theorem p878zo_inc_local (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (j r : ℕ) (hj : 1 ≤ j) (hr : r < 2*(j-1)) :
    p878zo_incK a b c d j r=0 ∧ p878zo_incQ a b c d j r=0 := by
  apply p878zl_prefix_local A β hA hβ _ _ _ _
    (p878zo_hybrid_admissible A β a b c d ha hc _ _)
    (p878zo_hybrid_admissible A β a b c d ha hc _ _) (j-1) r
  · intro n hn
    simp [p878zo_hybrid,show n < j+1 by omega,show n < j by omega]
  · intro n hn
    simp [p878zo_hybrid,show n < j+1 by omega,show n < j by omega]
  · exact hr

theorem p878zo_inc_lipschitz (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (j r : ℕ) :
    |p878zo_incK a b c d j r| ≤ p878zi_FK A r*p878zo_depthErr a b c d j ∧
    |p878zo_incQ a b c d j r| ≤ p878zi_FQ A r*p878zo_depthErr a b c d j := by
  apply p878zn_semi_lipschitz A β hA hβ _ _ _ _
    (p878zo_hybrid_admissible A β a b c d ha hc _ _)
    (p878zo_hybrid_admissible A β a b c d ha hc _ _)
  · exact (abs_nonneg _).trans (le_max_left _ _)
  · intro n
    exact (p878zo_hybrid_step_bound a c j n).trans (le_max_left _ _)
  · intro n
    exact (p878zo_hybrid_step_bound b d j n).trans (le_max_right _ _)
    
theorem p878zo_telescopeK (a b c d : ℕ → ℝ) (M r : ℕ) :
    (∑ j ∈ Finset.range M, p878zo_incK a b c d j r) =
    p878zl_dataK (p878zo_hybrid a c M) (p878zo_hybrid b d M) c d r := by
  induction M with
  | zero =>
    have h1 : p878zo_hybrid a c 0=c := by funext n; simp [p878zo_hybrid]
    have h2 : p878zo_hybrid b d 0=d := by funext n; simp [p878zo_hybrid]
    simp [p878zl_dataK,h1,h2]
  | succ M ih =>
    rw [Finset.sum_range_succ,ih]
    unfold p878zo_incK p878zl_dataK
    ring

theorem p878zo_telescopeQ (a b c d : ℕ → ℝ) (M r : ℕ) :
    (∑ j ∈ Finset.range M, p878zo_incQ a b c d j r) =
    p878zl_dataQ (p878zo_hybrid a c M) (p878zo_hybrid b d M) c d r := by
  induction M with
  | zero =>
    have h1 : p878zo_hybrid a c 0=c := by funext n; simp [p878zo_hybrid]
    have h2 : p878zo_hybrid b d 0=d := by funext n; simp [p878zo_hybrid]
    simp [p878zl_dataQ,h1,h2]
  | succ M ih =>
    rw [Finset.sum_range_succ,ih]
    unfold p878zo_incQ p878zl_dataQ
    ring

-- A cut at m+1 already determines the coefficient at 2m. Use the
-- exact Q locality theorem through the finite bridge, not a heuristic.
theorem p878zo_exact_prefix (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (m : ℕ) :
    p878zl_dataK a b c d (2*m)=∑ j ∈ Finset.range (m+2), p878zo_incK a b c d j (2*m) ∧
    p878zl_dataQ a b c d (2*m)=∑ j ∈ Finset.range (m+2), p878zo_incQ a b c d j (2*m) := by
  have hh := p878zl_prefix_local A β hA hβ _ _ _ _ ha
    (p878zo_hybrid_admissible A β a b c d ha hc (m+2) (m+2)) (m+1) (2*m)
    (fun n hn => by simp [p878zo_hybrid,show n < m+2 by omega])
    (fun n hn => by simp [p878zo_hybrid,show n < m+2 by omega]) (by omega)
  rw [p878zo_telescopeK,p878zo_telescopeQ]
  constructor
  · unfold p878zl_dataK at *
    linarith [hh.1]
  · unfold p878zl_dataQ at *
    linarith [hh.2]

end
end Lanzarini
