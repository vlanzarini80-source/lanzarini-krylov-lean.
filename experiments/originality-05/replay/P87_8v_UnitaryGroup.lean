import P87_8v_LocalGroupLaw
import P87_8v_LocalToGlobal
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878v_isometry_eq_on_powers (a b : ℕ → ℝ)
    (hp : ∀ n, 0 < b (n+1)) (T S : p871_L2 →ₗᵢ[ℂ] p871_L2)
    (h : ∀ k, T (p871_powerL2 a b k) = S (p871_powerL2 a b k)) : T = S := by
  have he : Set.EqOn T S (↑(Submodule.span ℂ (Set.range (p871_powerL2 a b))) : Set p871_L2) := by
    intro x hx
    apply Submodule.span_induction (p:=fun x _ => T x = S x) _ _ _ _ hx
    · rintro x ⟨k,rfl⟩
      exact h k
    · simp
    · intro x y _ _ hx hy
      simp only [map_add,hx,hy]
    · intro c x _ hx
      simp only [map_smul,hx]
  have hc := he.closure T.continuous S.continuous
  rw [(p878v_cyclic_span_dense a b hp).closure_eq] at hc
  exact LinearIsometry.ext (fun x => hc (Set.mem_univ x))

def p878v_localFlow (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) (t : ℝ) : p871_L2 →ₗᵢ[ℂ] p871_L2 :=
  if ht : 3*C*|t| < 1 then
    Classical.choose (p878v_local_isometry_exists a b C hC ha hb hp t ht)
  else 1

theorem p878v_localFlow_powers (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) (t : ℝ) (ht : 3*C*|t| < 1) (k : ℕ) :
    p878v_localFlow a b C hC ha hb hp t (p871_powerL2 a b k) = p873_series a b (t:ℂ) k := by
  unfold p878v_localFlow
  rw [dif_pos ht]
  exact Classical.choose_spec (p878v_local_isometry_exists a b C hC ha hb hp t ht) k

theorem p878v_localFlow_zero (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
    p878v_localFlow a b C hC ha hb hp 0 = 1 := by
  apply p878v_isometry_eq_on_powers a b hp
  intro k
  rw [p878v_localFlow_powers a b C hC ha hb hp 0 (by simp)]
  rw [Complex.ofReal_zero,p874_series_zero]; rfl

theorem p878v_localFlow_add (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) (t r : ℝ)
    (htr : 3*C*(|t|+|r|) < 1) :
    p878v_localFlow a b C hC ha hb hp (t+r) =
      p878v_localFlow a b C hC ha hb hp t * p878v_localFlow a b C hC ha hb hp r := by
  let T := p878v_localFlow a b C hC ha hb hp
  change T (t+r) = T t * T r
  have hc : 0 < 3*C := by positivity
  have ht : 3*C*|t| < 1 := by linarith [mul_nonneg hc.le (abs_nonneg r)]
  have hr : 3*C*|r| < 1 := by linarith [mul_nonneg hc.le (abs_nonneg t)]
  have hsum : 3*C*|t+r| < 1 := (mul_le_mul_of_nonneg_left (abs_add_le t r) hc.le).trans_lt htr
  apply p878v_isometry_eq_on_powers a b hp
  intro k
  change T (t+r) (p871_powerL2 a b k) = T t (T r (p871_powerL2 a b k))
  rw [p878v_localFlow_powers a b C hC ha hb hp (t+r) hsum,
    p878v_localFlow_powers a b C hC ha hb hp r hr]
  exact (p878v_local_add_on_series a b C hC ha hb hp t r htr (T t)
    (p878v_localFlow_powers a b C hC ha hb hp t ht) k).symm

theorem p878v_unitary_group_exists (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) :
    ∃ U : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2,
      (∀ x, U 0 x = x) ∧ (∀ t r x, U (t+r) x = U t (U r x)) ∧
      (∀ t k, 3*C*|t| < 1 → U t (p871_powerL2 a b k) = p873_series a b (t:ℂ) k) := by
  let F := p878v_localFlow a b C hC ha hb hp
  have hc : 0 < 3*C := by positivity
  have hR : 0 < 1/(3*C) := by positivity
  have hadd (x y : ℝ) (hxy : |x|+|y| < 1/(3*C)) : F (x+y) = F x * F y := by
    apply p878v_localFlow_add a b C hC ha hb hp
    have h := (lt_div_iff₀ hc).mp hxy
    linarith
  obtain ⟨G,hG0,hGadd,hGlocal⟩ := p878v_extend_local_monoid F (1/(3*C)) hR
    (p878v_localFlow_zero a b C hC ha hb hp) hadd
  have hsurj (t : ℝ) : Function.Surjective (G t) := by
    intro x
    refine ⟨G (-t) x,?_⟩
    change (G t * G (-t)) x = x
    rw [← hGadd,add_neg_cancel,hG0]
    rfl
  let U := fun t => LinearIsometryEquiv.ofSurjective (G t) (hsurj t)
  refine ⟨U,?_,?_,?_⟩
  · intro x
    change G 0 x = x
    rw [hG0]
    rfl
  · intro t r x
    change G (t+r) x = (G t * G r) x
    rw [hGadd]
  · intro t k ht
    change G t (p871_powerL2 a b k) = _
    have ht' : |t| < 1/(3*C) := (lt_div_iff₀ hc).2 (by linarith)
    rw [hGlocal t ht']
    exact p878v_localFlow_powers a b C hC ha hb hp t ht k

#print axioms p878v_isometry_eq_on_powers
#print axioms p878v_localFlow_powers
#print axioms p878v_localFlow_zero
#print axioms p878v_localFlow_add
#print axioms p878v_unitary_group_exists
end
end Lanzarini
