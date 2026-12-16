import P87_8v_GroupGram
open Filter
open scoped ENNReal BigOperators InnerProductSpace Topology
namespace Lanzarini
noncomputable section

theorem p878v_gram_linearCombination {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v w : ℕ → E)
    (h : ∀ i j, inner ℂ (w i) (w j) = inner ℂ (v i) (v j))
    (l m : ℕ →₀ ℂ) :
    inner ℂ (Finsupp.linearCombination ℂ w l) (Finsupp.linearCombination ℂ w m) =
      inner ℂ (Finsupp.linearCombination ℂ v l) (Finsupp.linearCombination ℂ v m) := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,h]

theorem p878v_gram_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v w : ℕ → E)
    (h : ∀ i j, inner ℂ (w i) (w j) = inner ℂ (v i) (v j))
    (l : ℕ →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ w l‖ = ‖Finsupp.linearCombination ℂ v l‖ := by
  have he := p878v_gram_linearCombination v w h l l
  simp only [inner_self_eq_norm_sq_to_K] at he
  have he' : ‖Finsupp.linearCombination ℂ w l‖^2 =
      ‖Finsupp.linearCombination ℂ v l‖^2 := by exact_mod_cast he
  nlinarith [norm_nonneg (Finsupp.linearCombination ℂ w l),
    norm_nonneg (Finsupp.linearCombination ℂ v l)]

theorem p878v_gram_isometryOnRange {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v w : ℕ → E)
    (h : ∀ i j, inner ℂ (w i) (w j) = inner ℂ (v i) (v j)) :
    ∃ T : (LinearMap.range (Finsupp.linearCombination ℂ v)) →ₗᵢ[ℂ] E,
      ∀ l : ℕ →₀ ℂ, T ((Finsupp.linearCombination ℂ v).rangeRestrict l) =
        Finsupp.linearCombination ℂ w l := by
  let L := Finsupp.linearCombination ℂ v
  let M := Finsupp.linearCombination ℂ w
  have hn (l : ℕ →₀ ℂ) : ‖M l‖ = ‖L l‖ := p878v_gram_norm v w h l
  have hk : LinearMap.ker L ≤ LinearMap.ker M := by
    intro l hl
    have hL : L l = 0 := LinearMap.mem_ker.mp hl
    apply LinearMap.mem_ker.mpr
    apply norm_eq_zero.mp
    rw [hn,hL,norm_zero]
  let f := (LinearMap.ker L).liftQ M hk ∘ₗ L.quotKerEquivRange.symm.toLinearMap
  have hf (l : ℕ →₀ ℂ) : f (L.rangeRestrict l) = M l := by
    have he : L.quotKerEquivRange (Submodule.Quotient.mk l) = L.rangeRestrict l := by
      apply Subtype.ext
      exact LinearMap.quotKerEquivRange_apply_mk L l
    unfold f
    rw [← he]
    simp [Submodule.liftQ_apply]
  refine ⟨⟨f,?_⟩,hf⟩
  intro x
  obtain ⟨l,hl⟩ := x.property
  have he : L.rangeRestrict l = x := Subtype.ext hl
  rw [← he,hf,hn]
  rfl

#print axioms p878v_gram_linearCombination
#print axioms p878v_gram_norm
#print axioms p878v_gram_isometryOnRange
end
end Lanzarini
