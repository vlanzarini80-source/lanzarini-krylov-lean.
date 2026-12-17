import P87_8u_GroupSpatialDerivatives
open Filter
open scoped ENNReal InnerProductSpace Topology
namespace Lanzarini
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem p878v_graph_lipschitz (A : H →ₗ.[ℂ] H) (hA : A.IsClosable)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (h0 : ∀ x, U 0 x = x)
    (hcore : ∀ (x : A.domain) (t : ℝ), HasDerivAt (fun r : ℝ => U r x.val)
      (U t ((-Complex.I) • A x)) t)
    (t : ℝ) (x : A.closure.domain) :
    ‖U t x.val-x.val‖ ≤ ‖A.closure x‖ * |t| := by
  have hc : ∀ z : A.domain, ‖U t z.val-z.val‖ ≤ ‖A z‖ * |t| := by
    intro z
    have hg : ∀ r ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (fun q : ℝ => U q z.val) r :=
      fun r _ => (hcore z r).differentiableAt
    have hb : ∀ r ∈ (Set.univ : Set ℝ), ‖deriv (fun q : ℝ => U q z.val) r‖ ≤ ‖A z‖ := by
      intro r _
      rw [(hcore z r).deriv,(U r).norm_map,norm_smul,norm_neg,Complex.norm_I,one_mul]
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hg hb (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
    simpa [h0,Real.norm_eq_abs] using h
  let S : Set (H × H) := {q | ‖U t q.1-q.1‖ ≤ ‖q.2‖*|t|}
  have hclosed : IsClosed S :=
    isClosed_le (((U t).continuous.comp continuous_fst).sub continuous_fst).norm
      (continuous_snd.norm.mul continuous_const)
  have hsub : (↑A.graph : Set (H × H)) ⊆ S := by
    intro q hq
    obtain ⟨z,hz1,hz2⟩ := A.mem_graph_iff.mp hq
    change ‖U t q.1-q.1‖ ≤ ‖q.2‖*|t|
    rw [← hz1,← hz2]
    exact hc z
  have hx : (x.val,A.closure x) ∈ A.closure.graph := A.closure.mem_graph_iff.mpr ⟨x,rfl,rfl⟩
  rw [← hA.graph_closure_eq_closure_graph] at hx
  have hx' : (x.val,A.closure x) ∈ closure (↑A.graph : Set (H × H)) := by
    simpa only [← Submodule.topologicalClosure_coe] using hx
  exact closure_minimal hsub hclosed hx'

theorem p878v_generator_forward (A : H →ₗ.[ℂ] H) (hA : A.IsClosable)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (h0 : ∀ x, U 0 x = x)
    (hcore : ∀ (x : A.domain) (t : ℝ), HasDerivAt (fun r : ℝ => U r x.val)
      (U t ((-Complex.I) • A x)) t)
    (x : A.closure.domain) :
    HasDerivAt (fun t : ℝ => U t x.val) ((-Complex.I) • A.closure x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε/4 := by positivity
  have hx : (x.val,A.closure x) ∈ A.closure.graph := A.closure.mem_graph_iff.mpr ⟨x,rfl,rfl⟩
  rw [← hA.graph_closure_eq_closure_graph] at hx
  have hx' : (x.val,A.closure x) ∈ closure (↑A.graph : Set (H × H)) := by
    simpa only [← Submodule.topologicalClosure_coe] using hx
  obtain ⟨p,hp,hpd⟩ := Metric.mem_closure_iff.mp hx' (ε/4) hε4
  obtain ⟨v,hv1,hv2⟩ := A.mem_graph_iff.mp hp
  have hv : ‖A.closure x - A v‖ < ε/4 := by
    rw [Prod.dist_eq] at hpd
    have h := (le_max_right (dist (x.val,A.closure x).1 p.1)
      (dist (x.val,A.closure x).2 p.2)).trans_lt hpd
    simpa [dist_eq_norm,← hv2] using h
  have hvD : v.val ∈ A.closure.domain := LinearPMap.domain_mono.monotone A.le_closure v.property
  let vc : A.closure.domain := ⟨v.val,hvD⟩
  have hvc : A.closure vc = A v := by
    have hvGraph : (v.val,A v) ∈ A.graph := A.mem_graph_iff.mpr ⟨v,rfl,rfl⟩
    have he := LinearPMap.le_graph_of_le A.le_closure hvGraph
    obtain ⟨w,hw1,hw2⟩ := A.closure.mem_graph_iff.mp he
    have hw : w = vc := Subtype.ext hw1
    rwa [hw] at hw2
  let w := x-vc
  have hw : A.closure w = A.closure x-A v := by
    change A.closure.toFun (x-vc) = _
    rw [map_sub]
    change A.closure x-A.closure vc = _
    rw [hvc]
  have hder := hcore v 0
  rw [h0] at hder
  rw [hasDerivAt_iff_tendsto_slope_zero,Metric.tendsto_nhds] at hder
  filter_upwards [hder (ε/4) hε4,self_mem_nhdsWithin] with t ht ht0
  have htne : t ≠ 0 := ht0
  let dx := t⁻¹ • (U t x.val-x.val)
  let dv := t⁻¹ • (U t v.val-v.val)
  let y := (-Complex.I) • A.closure x
  let yv := (-Complex.I) • A v
  have h1 : ‖dx-dv‖ ≤ ‖A.closure x-A v‖ := by
    have he : dx-dv = t⁻¹ • (U t w.val-w.val) := by
      dsimp [dx,dv,w,vc]
      simp only [Submodule.coe_sub,map_sub,smul_sub]
      abel
    rw [he,norm_smul,norm_inv,Real.norm_eq_abs]
    have hbound := p878v_graph_lipschitz A hA U h0 hcore t w
    calc
      |t|⁻¹ * ‖U t w.val-w.val‖ ≤ |t|⁻¹*(‖A.closure w‖*|t|) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ‖A.closure x-A v‖ := by rw [hw]; field_simp [abs_ne_zero.mpr htne]
  have h2 : ‖dv-yv‖ < ε/4 := by simpa [dv,yv,dist_eq_norm,h0] using ht
  have h3 : ‖yv-y‖ < ε/4 := by
    dsimp [yv,y]
    rw [← smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul,norm_sub_rev]
    exact hv
  have htri : ‖dx-y‖ ≤ ‖dx-dv‖+‖dv-yv‖+‖yv-y‖ := by
    have he : dx-y = (dx-dv)+(dv-yv)+(yv-y) := by abel
    calc
      ‖dx-y‖ = ‖(dx-dv)+(dv-yv)+(yv-y)‖ := by rw [he]
      _ ≤ ‖(dx-dv)+(dv-yv)‖+‖yv-y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (norm_add_le _ _) _
  change dist (t⁻¹ • (U (0+t) x.val-U 0 x.val)) y < ε
  simp only [zero_add,h0,dist_eq_norm]
  change ‖dx-y‖ < ε
  linarith

theorem p878v_generator_reverse (A : H →ₗ.[ℂ] H)
    (hd : Dense (↑A.domain : Set H)) (hA : A.closure = A.adjoint)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (h0 : ∀ x, U 0 x = x)
    (hcore : ∀ x : A.domain, HasDerivAt (fun t : ℝ => U t x.val) ((-Complex.I) • A x) 0)
    (x y : H) (hy : HasDerivAt (fun t : ℝ => U t x) y 0) :
    ∃ v : A.closure.domain, v.val=x ∧ y=(-Complex.I) • A.closure v := by
  have hpair (z : A.domain) : inner ℂ (Complex.I • y) z.val = inner ℂ x (A z) := by
    have hz := hcore z
    have h := HasDerivAt.inner ℂ hy hz
    have he : (fun t : ℝ => inner ℂ (U t x) (U t z.val)) =
        fun _ : ℝ => inner ℂ x z.val := by
      funext t
      exact (U t).inner_map_map x z.val
    rw [he] at h
    have hd := h.unique (hasDerivAt_const _ _)
    rw [h0,h0,inner_smul_right] at hd
    rw [inner_smul_left,Complex.conj_I]
    have hmul := congrArg (fun z : ℂ => (-Complex.I)*z) hd
    simp only [mul_add,mul_zero] at hmul
    calc
      (-Complex.I)*inner ℂ y z.val =
        (-Complex.I)*inner ℂ y z.val + ((-Complex.I)*(-Complex.I)+1)*inner ℂ x (A z) := by
          rw [neg_mul_neg,Complex.I_mul_I,neg_add_cancel,zero_mul,add_zero]
      _ = inner ℂ x (A z) := by linear_combination hmul
  have hg := p872_adjoint_of_pair A hd (Complex.I • y) x hpair
  rw [← hA] at hg
  obtain ⟨v,hv,hv'⟩ := A.closure.mem_graph_iff.mp hg
  refine ⟨v,hv,?_⟩
  rw [hv',smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

#print axioms p878v_graph_lipschitz
#print axioms p878v_generator_forward
#print axioms p878v_generator_reverse
end
end Lanzarini
