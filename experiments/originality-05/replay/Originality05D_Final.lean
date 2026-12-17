import Originality05D_Normalized
namespace Lanzarini.Originality05D
open Finset
open Originality05C
noncomputable section

-- Uniform across all pairs of bounded positive zero-diagonal chains, for the
-- original K-only analytic observation norm and all physical bonds n+1.
theorem physical_factorial_multibond (A β R : ℝ) (hβ : 0<β)
    (hβA : β≤A) (hR : 1<β*R) :
    ∃ C : ℝ, 0≤C ∧ ∀ (b d : ℕ→ℝ),
      p878zl_admissible A β p878zk_flat b → p878zl_admissible A β p878zk_flat d →
      ∀ n : ℕ, factWeight n*|b (n+1)-d (n+1)| ≤ C*originality02_KDist R b d := by
  have hT : 1≤(A/β)^2 := by
    have hh : 1≤A/β := (le_div_iff₀ hβ).mpr (by simpa using hβA)
    nlinarith
  obtain ⟨C,hC,h⟩ := weighted_triangular_stability ((A/β)^2) β R hT hR
  refine ⟨C/(2*β),by positivity,?_⟩
  intro b d hb hd n
  have hR0 : 0≤R := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hβ.le h.le; linarith
  have hD := observation_nonneg A β R hβ hR0 b d hb hd
  have hw := h (originality02_KDist R b d) (weightedX b d) (weightedY b d) (weightedL b d)
    hD (weightedY_bound A β R hβ hR b d hb hd)
    (weightedL_bound A β hβ b d hb hd) (normalized_secant A β hβ b d hb hd) n
  unfold weightedX at hw
  rw [abs_mul,abs_of_pos (factWeight_pos n)] at hw
  exact squared_to_ordinary β (b (n+1)) (d (n+1)) (factWeight n) _ C hβ
    (hb.2.2 (n+1)).1 (hd.2.2 (n+1)).1 (factWeight_pos n).le hw

theorem physical_factorial_norm (A β R : ℝ) (hβ : 0<β)
    (hβA : β≤A) (hR : 1<β*R) :
    ∃ C : ℝ, 0≤C ∧ ∀ (b d : ℕ→ℝ),
      p878zl_admissible A β p878zk_flat b → p878zl_admissible A β p878zk_flat d →
      p878zl_paramDist factWeight factWeight p878zk_flat b p878zk_flat d ≤ C*originality02_KDist R b d := by
  obtain ⟨C,hC,h⟩ := physical_factorial_multibond A β R hβ hβA hR
  refine ⟨C,hC,?_⟩
  intro b d hb hd
  have hR0 : 0≤R := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hβ.le h.le; linarith
  have hD := observation_nonneg A β R hβ hR0 b d hb hd
  unfold p878zl_paramDist
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  unfold p878zl_paramTerm
  apply max_le
  · simp
    positivity
  · exact h b d hb hd n

#print axioms physical_factorial_multibond
#print axioms physical_factorial_norm
end
end Lanzarini.Originality05D
