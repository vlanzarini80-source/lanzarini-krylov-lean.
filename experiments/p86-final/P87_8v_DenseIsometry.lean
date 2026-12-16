import P87_8v_GramIsometry
open Filter
open scoped ENNReal BigOperators InnerProductSpace Topology
namespace Lanzarini
noncomputable section

theorem p878v_dense_isometryExtension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S : Submodule ℂ E)
    (hd : Dense (S : Set E)) (F : S →ₗᵢ[ℂ] E) :
    ∃ T : E →ₗᵢ[ℂ] E, ∀ x : S, T x = F x := by
  let e := S.subtypeL
  have he : DenseRange e := by
    change Dense (Set.range e)
    have hset : Set.range e = (S : Set E) := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x,hx⟩,rfl⟩
    rw [hset]
    exact hd
  have hu : IsUniformInducing e := S.subtypeₗᵢ.isometry.isUniformInducing
  let g := F.toContinuousLinearMap.extend e he hu
  have hg (x : S) : g (e x) = F x := F.toContinuousLinearMap.extend_eq e he hu x
  have hn (x : E) : ‖g x‖ = ‖x‖ := by
    refine he.induction_on (p := fun y : E => ‖g y‖ = ‖y‖) x (isClosed_eq g.continuous.norm continuous_norm) ?_
    intro y
    rw [hg,F.norm_map]
    rfl
  exact ⟨⟨g.toLinearMap,hn⟩,hg⟩

theorem p878v_gram_isometryExtension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (v w : ℕ → E)
    (hd : Dense (↑(LinearMap.range (Finsupp.linearCombination ℂ v)) : Set E))
    (h : ∀ i j, inner ℂ (w i) (w j) = inner ℂ (v i) (v j)) :
    ∃ T : E →ₗᵢ[ℂ] E, ∀ k, T (v k) = w k := by
  obtain ⟨F,hF⟩ := p878v_gram_isometryOnRange v w h
  obtain ⟨T,hT⟩ := p878v_dense_isometryExtension _ hd F
  refine ⟨T,?_⟩
  intro k
  have h := (hT ((Finsupp.linearCombination ℂ v).rangeRestrict (Finsupp.single k 1))).trans
    (hF (Finsupp.single k 1))
  simpa [Finsupp.linearCombination_single] using h

theorem p878v_local_isometry_exists (a b : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hp : ∀ n, 0 < b (n+1)) (t : ℝ) (ht : 3*C*|t| < 1) :
    ∃ T : p871_L2 →ₗᵢ[ℂ] p871_L2,
      ∀ k, T (p871_powerL2 a b k) = p873_series a b (t:ℂ) k := by
  apply p878v_gram_isometryExtension (p871_powerL2 a b) (p873_series a b (t:ℂ))
  · rw [Finsupp.range_linearCombination]
    exact p878v_cyclic_span_dense a b hp
  · intro i j
    exact p878v_shiftedSeries_gram a b C hC ha hb hp i j t ht

#print axioms p878v_dense_isometryExtension
#print axioms p878v_gram_isometryExtension
#print axioms p878v_local_isometry_exists
end
end Lanzarini
