import P87_2_NoDefect
open scoped ENNReal BigOperators
open Filter
namespace Lanzarini
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem p872_single_domain (n : ℕ) (c : ℂ) :
    (lp.single (2 : ℝ≥0∞) n c : p871_L2) ∈ p871_domain := by
  refine ⟨n, ?_⟩
  intro j hj
  rw [lp.coeFn_single]
  exact Pi.single_eq_of_ne (M := fun _ : ℕ => ℂ) (ne_of_gt hj) c

theorem p872_dense_domain : Dense (p871_domain : Set p871_L2) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  intro x _
  have hs := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) x
  apply p871_domain.isClosed_topologicalClosure.mem_of_tendsto hs
  exact Eventually.of_forall (fun s => p871_domain.le_topologicalClosure
    (p871_domain.sum_mem (fun n _ => p872_single_domain n (x n))))

#print axioms p872_single_domain
#print axioms p872_dense_domain
end Lanzarini
