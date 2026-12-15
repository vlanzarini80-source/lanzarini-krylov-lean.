import P87_2_Density
import Mathlib.Analysis.InnerProductSpace.l2Space
open scoped ENNReal InnerProductSpace BigOperators
namespace Lanzarini
noncomputable section
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
def p872_e (a b : ℕ → ℝ) (n : ℕ) (c : ℂ) : (p871_minimal a b).domain :=
  ⟨lp.single 2 n c, p872_single_domain n c⟩

theorem p872_e_action (a b : ℕ → ℝ) (n : ℕ) (c : ℂ) :
    p871_minimal a b (p872_e a b n c) =
      (lp.single 2 n ((a n : ℂ)*c) + lp.single 2 (n+1) ((b (n+1):ℂ)*c) +
       if n = 0 then 0 else lp.single 2 (n-1) ((b n : ℂ)*c)) := by
  apply lp.ext
  funext j
  change p871_step a b (fun i => (lp.single 2 n c : p871_L2) i) j = _
  by_cases hn : n = 0 <;> by_cases hj : j = 0
  all_goals simp only [p871_step, lp.coeFn_add, Pi.add_apply, lp.coeFn_single, Pi.single_apply, hn, hj, if_true, if_false, lp.coeFn_zero, Pi.zero_apply]
  all_goals split_ifs
  all_goals try omega
  all_goals try simp only [mul_zero, zero_add, add_zero]
  all_goals try contradiction
  all_goals congr 3 <;> omega

theorem p872_e_inner (a b : ℕ → ℝ) (n : ℕ) (c : ℂ) (u : p871_L2) :
    ⟪p871_minimal a b (p872_e a b n c), u⟫_ℂ =
      p871_step a b (fun j => u j) n * (starRingEnd ℂ) c := by
  rw [p872_e_action]
  by_cases hn : n = 0
  · simp [hn, p871_step, inner_add_left, lp.inner_single_left, RCLike.inner_apply]
    ring
  · simp [hn, p871_step, inner_add_left, lp.inner_single_left, RCLike.inner_apply]
    ring

theorem p872_adjoint_recurrence (a b : ℕ → ℝ) (u : (p871_minimal a b).adjoint.domain) (n : ℕ) :
    ((p871_minimal a b).adjoint u) n = p871_step a b (fun j => u.val j) n := by
  have hd : Dense (↑(p871_minimal a b).domain : Set p871_L2) := p872_dense_domain
  have h := LinearPMap.adjoint_isFormalAdjoint hd u (p872_e a b n 1)
  have hh := congrArg (starRingEnd ℂ) h
  simp only [inner_conj_symm] at hh
  change ⟪(lp.single 2 n 1 : p871_L2), (p871_minimal a b).adjoint u⟫_ℂ = _ at hh
  rw [lp.inner_single_left, RCLike.inner_apply, p872_e_inner] at hh
  simpa using hh

theorem p872_adjoint_no_defect (a b : ℕ → ℝ) (u : (p871_minimal a b).adjoint.domain) (z : ℂ)
    (hz : z.im ≠ 0) (hb : ∀ n, 0 < b (n+1))
    (hdiv : ¬ Summable (fun n => 1 / b (n+1)))
    (h : (p871_minimal a b).adjoint u = z • u.val) : u.val = 0 := by
  apply p872_lp_no_defect a b u.val z hz hb hdiv
  intro n
  rw [← p872_adjoint_recurrence a b u n, h]
  rfl

theorem p872_domain_expansion (a b : ℕ → ℝ) (x : (p871_minimal a b).domain) :
    ∃ k : ℕ, x = ∑ n ∈ Finset.range (k+1), p872_e a b n (x.val n) := by
  obtain ⟨k,hk⟩ := x.property
  refine ⟨k, ?_⟩
  apply Subtype.ext
  rw [Submodule.coe_sum]
  apply lp.ext
  funext n
  simp only [p872_e, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  split_ifs with hn
  · rfl
  · exact hk n (by simp only [Finset.mem_range] at hn; omega)

theorem p872_minimal_symmetric (a b : ℕ → ℝ) :
    (p871_minimal a b).IsFormalAdjoint (p871_minimal a b) := by
  intro x y
  obtain ⟨k,hk⟩ := p872_domain_expansion a b x
  have h := hk
  -- Expand only the first argument, retaining the original coefficients.
  calc
    ⟪p871_minimal a b x, y.val⟫_ℂ =
        ∑ n ∈ Finset.range (k+1), ⟪p871_minimal a b (p872_e a b n (x.val n)), y.val⟫_ℂ := by
      conv_lhs => rw [hk]
      change ⟪(p871_minimal a b).toFun (∑ n ∈ Finset.range (k+1), p872_e a b n (x.val n)), y.val⟫_ℂ = _
      rw [map_sum, sum_inner]
      rfl
    _ = ∑ n ∈ Finset.range (k+1), ⟪(p872_e a b n (x.val n)).val, p871_minimal a b y⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro n _
      rw [p872_e_inner]
      change _ = ⟪(lp.single 2 n (x.val n) : p871_L2), p871_minimal a b y⟫_ℂ
      rw [lp.inner_single_left, RCLike.inner_apply]
      rfl
    _ = ⟪x.val, p871_minimal a b y⟫_ℂ := by
      rw [← sum_inner, ← Submodule.coe_sum, ← hk]

#print axioms p872_e_action
#print axioms p872_e_inner
#print axioms p872_adjoint_recurrence
#print axioms p872_adjoint_no_defect
#print axioms p872_domain_expansion
#print axioms p872_minimal_symmetric
end
end Lanzarini
