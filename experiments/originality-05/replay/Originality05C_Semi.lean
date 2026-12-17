import Originality05C_Join
import Originality05_NormBridge
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem originality05C_semi_finite_raw (A β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : p878zl_admissible A β p878zk_flat b)
    (p M : ℕ) (z : Fin M) (hz : z.val=0) (hM : 2*p+1<M) :
    iteratedDeriv (2*p) (p878ze_K p878zk_flat b) 0 =
      iteratedDeriv (2*p) (p878zd_K M (fun _ => 0) (p878_finB M b) z) 0 := by
  let C := max 1 A
  have hC1 : 1≤C := le_max_left _ _
  have hC0 : 0<C := by linarith
  have hAC : A≤C := le_max_right _ _
  have hb' : p878zl_admissible C β p878zk_flat b :=
    ⟨hb.1,fun n => (hb.2.1 n).trans hAC,fun n => ⟨(hb.2.2 n).1,(hb.2.2 n).2.trans hAC⟩⟩
  have hrad : 0 < 1/(6*C) := by positivity
  have hCR : 3*C*(1/(6*C)) < 1 := by field_simp; linarith
  have hjet := (p878ze_KQ_analytic_jet p878zk_flat b C (1/(6*C)) hC0 hrad hCR
    (p878zl_growth C hC0.le _ hb'.2.1)
    (p878zl_growth C hC0.le b (p878zl_edge_abs C β hβ _ _ hb'))).2.2.1
  have hcut := (p878zl_cut C β hC1 hβ _ _ hb' M z hz (2*p) hM).1
  rw [hjet (2*p), p878zd_K_deriv] at hcut
  change _ = iteratedDeriv (2*p) (p878zd_K M (fun _ => 0) (p878_finB M b) z) 0 / ((2*p).factorial:ℝ) at hcut
  exact (div_left_inj' (show ((2*p).factorial:ℝ) ≠ 0 by positivity)).mp hcut

theorem originality05C_semi_walk_leibniz (A β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : p878zl_admissible A β p878zk_flat b)
    (p M : ℕ) (z : Fin M) (hz : z.val=0) (hM : 2*p+1<M) :
    iteratedDeriv (2*p) (p878ze_K p878zk_flat b) 0 =
      (∑ k ∈ Finset.range (2*p+1), ∑ i : Fin M,
        (i.val:ℂ)* ((-1:ℂ)^(p+k) * ((2*p).choose k:ℂ)) *
        (∑ u : Fin k → Fin M, ∑ v : Fin (2*p-k) → Fin M,
          star (p878y_pathTerm (jacobiComplex M (fun _ => 0) (p878_finB M b)) z k i u) *
          p878y_pathTerm (jacobiComplex M (fun _ => 0) (p878_finB M b)) z (2*p-k) i v)).re := by
  rw [originality05C_semi_finite_raw A β hβ b hb p M z hz hM,
      originality05C_raw_leibniz]
  simp_rw [originality05C_walk_pair]

#print axioms originality05C_semi_finite_raw
#print axioms originality05C_semi_walk_leibniz
end
end Lanzarini
