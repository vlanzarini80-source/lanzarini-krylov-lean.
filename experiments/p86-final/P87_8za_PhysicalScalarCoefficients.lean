import P87_8za_ScalarTailIndependence
import P87_8z_PhysicalDefectAmplitude
open scoped BigOperators
namespace Lanzarini
noncomputable section

theorem p878za_jacobiComplex_band (N : ℕ) (a b : Fin N → ℝ) (i j : Fin N)
    (h : i.val > j.val+1 ∨ j.val > i.val+1) : jacobiComplex N a b i j = 0 := by
  have he : i≠j := by intro e; subst j; omega
  have h1 : i.val+1≠j.val := by omega
  have h2 : j.val+1≠i.val := by omega
  simp [jacobiComplex,jacobiReal,jacobiRealEntry,he,h1,h2]

theorem p878za_jacobiComplex_tail_congr (N : ℕ) (a c b : Fin N → ℝ)
    (m : ℕ) (ha : ∀ i : Fin N, i.val < m → a i=c i) (i j : Fin N)
    (h : i ≠ j ∨ i.val < m) : jacobiComplex N a b i j = jacobiComplex N c b i j := by
  by_cases he : i=j
  · subst j
    have hm : i.val < m := by simpa using h
    simp [jacobiComplex,jacobiReal,jacobiRealEntry,ha i hm]
  · simp [jacobiComplex,jacobiReal,jacobiRealEntry,he]

-- Exact finite formal coefficient of -Re <{N,H}>/2:
-- the factorials and phases come from the exponential, the weight from the
-- anticommutator. All matrix powers use the original Jacobi matrix.
def p878za_scalarTaylorCoefficient (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) : ℝ :=
  -(∑ k ∈ Finset.range (r+1), ∑ i : Fin N, ∑ j : Fin N,
    (((i.val:ℂ)+(j.val:ℂ))/2 *
      (star ((-Complex.I)^k/(k.factorial:ℂ)) *
        (((-Complex.I)^(r-k))/((r-k).factorial:ℂ)))) *
      (star ((jacobiComplex N a b ^ k) i z) * jacobiComplex N a b i j *
        ((jacobiComplex N a b ^ (r-k)) j z))).re

-- Coefficientwise exact independence for the actual anticommutator below
-- depth 2m. No assumption on any diagonal at index ≥ m.
theorem p878za_physical_scalar_coefficient_tail (N : ℕ) (a c b : Fin N → ℝ)
    (m r : ℕ) (ha : ∀ i : Fin N, i.val < m → a i=c i)
    (z : Fin N) (hz : z.val=0) (hr : r < 2*m) :
    p878za_scalarTaylorCoefficient N a b z r =
      p878za_scalarTaylorCoefficient N c b z r := by
  unfold p878za_scalarTaylorCoefficient
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  apply p878za_scalar_coefficient_tail_independent (jacobiComplex N a b) (jacobiComplex N c b)
    (p878za_jacobiComplex_band N a b) (p878za_jacobiComplex_band N c b)
    m (p878za_jacobiComplex_tail_congr N a c b m ha) z hz k (r-k)
  have hk' := Finset.mem_range.mp hk
  omega

#print axioms p878za_jacobiComplex_band
#print axioms p878za_jacobiComplex_tail_congr
#print axioms p878za_physical_scalar_coefficient_tail
end
end Lanzarini
