import P87_1_SemiInfiniteAnalytic
open scoped BigOperators
namespace Lanzarini
theorem p872_carleman_boundary_contradiction
    (b v : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hb : ∀ n, 0 < b (n+1))
    (hdiv : ¬ Summable (fun n => 1 / b (n+1)))
    (hv : Summable v)
    (hbound : ∀ n, c ≤ b (n+1) * (v n + v (n+1))) : False := by
  apply hdiv
  have hs : Summable (fun n => v n + v (n+1)) :=
    hv.add ((summable_nat_add_iff 1).2 hv)
  have ht := hs.div_const c
  apply Summable.of_nonneg_of_le (fun n => div_nonneg zero_le_one (hb n).le) _ ht
  intro n
  apply (le_div_iff₀ hc).2
  rw [one_div, inv_mul_eq_div]
  exact (div_le_iff₀ (hb n)).2 (by simpa [mul_comm] using hbound n)
#print axioms p872_carleman_boundary_contradiction
end Lanzarini
