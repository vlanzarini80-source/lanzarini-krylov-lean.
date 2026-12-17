import P87_2_Adjoint
open scoped InnerProductSpace ENNReal
namespace Lanzarini
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem p872_adjoint_of_pair (T : H →ₗ.[ℂ] H) (hd : Dense (↑T.domain : Set H))
    (u v : H) (h : ∀ x : T.domain, ⟪u, x.val⟫_ℂ = ⟪v, T x⟫_ℂ) :
    (v,u) ∈ T.adjoint.graph := by
  have hv : v ∈ T.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists v ⟨u,h⟩
  refine (T.adjoint.mem_graph_iff).mpr ⟨⟨v,hv⟩, rfl, ?_⟩
  rw [LinearPMap.adjoint_apply_of_dense hd]
  exact LinearPMap.adjointAux_unique hd _ h

theorem p872_defect_pair_zero (A : H →ₗ.[ℂ] H)
    (hplus : ∀ x : A.domain, A x = Complex.I • x.val → x.val = 0)
    (hminus : ∀ x : A.domain, A x = (-Complex.I) • x.val → x.val = 0)
    (u v : A.domain) (hu : A u = v.val) (hv : A v = -u.val) : u.val = 0 ∧ v.val = 0 := by
  change A.toFun u = v.val at hu
  change A.toFun v = -u.val at hv
  let p := u - Complex.I • v
  let m := u + Complex.I • v
  have hp : A p = Complex.I • p.val := by
    change A.toFun (u - Complex.I • v) = _
    simp only [p, map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul, hu, hv, smul_sub, smul_smul, Complex.I_mul_I, smul_neg, neg_one_smul]
    abel
  have hm : A m = (-Complex.I) • m.val := by
    change A.toFun (u + Complex.I • v) = _
    simp only [m, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, hu, hv, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, smul_neg]
    abel
  have h1 := hplus p hp
  have h2 := hminus m hm
  change u.val - Complex.I • v.val = 0 at h1
  change u.val + Complex.I • v.val = 0 at h2
  have h3 : u.val = Complex.I • v.val := sub_eq_zero.mp h1
  have h4 : Complex.I • v.val + Complex.I • v.val = 0 := by rw [h3] at h2; exact h2
  have h5 : (2 : ℂ) • (Complex.I • v.val) = 0 := by simpa [two_smul] using h4
  have h6 : Complex.I • v.val = 0 := (smul_eq_zero.mp h5).resolve_left (by norm_num)
  exact ⟨h3.trans h6, (smul_eq_zero.mp h6).resolve_left Complex.I_ne_zero⟩

theorem p872_adjoint_le_closure_of_no_defect (T : H →ₗ.[ℂ] H)
    (hd : Dense (↑T.domain : Set H)) (hc : T.IsClosable)
    (hle : T.closure ≤ T.adjoint)
    (hplus : ∀ x : T.adjoint.domain, T.adjoint x = Complex.I • x.val → x.val = 0)
    (hminus : ∀ x : T.adjoint.domain, T.adjoint x = (-Complex.I) • x.val → x.val = 0) :
    T.adjoint ≤ T.closure := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let G : Submodule ℂ (WithLp 2 (H × H)) := T.closure.graph.comap e.toLinearMap
  let A : Submodule ℂ (WithLp 2 (H × H)) := T.adjoint.graph.comap e.toLinearMap
  have hGA : G ≤ A := fun _ h => LinearPMap.le_graph_of_le hle h
  have hGc : IsClosed (↑G : Set (WithLp 2 (H × H))) :=
    hc.closure_isClosed.preimage e.continuous
  letI : IsClosed (↑G : Set (WithLp 2 (H × H))) := hGc
  letI : CompleteSpace G := IsClosed.completeSpace_coe
  letI : G.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace G
  have hzero (w : WithLp 2 (H × H)) (hwA : w ∈ A) (hwG : w ∈ Gᗮ) : w = 0 := by
    have hwg : (w.ofLp.1,w.ofLp.2) ∈ T.adjoint.graph := hwA
    obtain ⟨u, hu1, hu2⟩ := T.adjoint.mem_graph_iff.mp hwg
    have hpair : ∀ x : T.domain, ⟪-w.ofLp.1, x.val⟫_ℂ = ⟪w.ofLp.2, T x⟫_ℂ := by
      intro x
      let y := e.symm (x.val, T x)
      have hy : y ∈ G := by
        change e y ∈ T.closure.graph
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact LinearPMap.le_graph_of_le T.le_closure (T.mem_graph_iff.mpr ⟨x,rfl,rfl⟩)
      have hh := (Submodule.mem_orthogonal G w).mp hwG y hy
      rw [WithLp.prod_inner_apply] at hh
      have hy' : y.ofLp = (x.val, T x) := e.apply_symm_apply _
      rw [hy'] at hh
      have hh' := congrArg (starRingEnd ℂ) hh
      simp only [map_add, inner_conj_symm, map_zero] at hh'
      rw [inner_neg_left]
      exact (eq_neg_of_add_eq_zero_right hh').symm
    obtain ⟨v,hv1,hv2⟩ := T.adjoint.mem_graph_iff.mp
      (p872_adjoint_of_pair T hd (-w.ofLp.1) w.ofLp.2 hpair)
    have hz := p872_defect_pair_zero T.adjoint hplus hminus u v
      (hu2.trans hv1.symm) (hv2.trans (congrArg Neg.neg hu1.symm))
    apply e.injective
    change w.ofLp = (0,0)
    exact Prod.ext (hu1.symm.trans hz.1) (hv1.symm.trans hz.2)
  apply LinearPMap.le_of_le_graph
  intro q hq
  let w := e.symm q
  have hw : w ∈ A := by
    change e w ∈ T.adjoint.graph
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have hs : w ∈ G ⊔ Gᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; exact Submodule.mem_top
  obtain ⟨g,hg,r,hr,heq⟩ := Submodule.mem_sup.mp hs
  have hrA : r ∈ A := by
    have hh := A.sub_mem hw (hGA hg)
    rw [← heq, add_sub_cancel_left] at hh
    exact hh
  have hr0 := hzero r hrA hr
  rw [hr0, add_zero] at heq
  have hwG : w ∈ G := heq ▸ hg
  change e w ∈ T.closure.graph at hwG
  rwa [ContinuousLinearEquiv.apply_symm_apply] at hwG

#print axioms p872_adjoint_of_pair
#print axioms p872_defect_pair_zero
#print axioms p872_adjoint_le_closure_of_no_defect
end
end Lanzarini
