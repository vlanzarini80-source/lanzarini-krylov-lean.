import Originality02_Symmetry
import Originality02_EdgeBounds
import P87_8zs_OriginalBridge
namespace Lanzarini
noncomputable section
open scoped Topology BigOperators
open Filter

theorem originality02_flat_semi_Q (A β : ℝ) (hA : 1≤A) (hβ : 0<β)
    (b : ℕ→ℝ) (hb : p878zl_admissible A β p878zk_flat b) (r : ℕ) :
    p878ze_QCoeff p878zk_flat b r = 0 := by
  let z : Fin (r+2) := ⟨0,by omega⟩
  obtain ⟨_,hq⟩ := p878zl_cut A β hA hβ p878zk_flat b hb (r+2) z rfl r (by omega)
  rw [hq,p878zs_bridge_Q_eq]
  exact originality02_flat_Q _ z r

def originality02_KDist (R : ℝ) (b d : ℕ→ℝ) : ℝ :=
  ∑' r : ℕ, |p878zl_dataK p878zk_flat b p878zk_flat d r| * R^r

theorem originality02_KDist_eq (A β R : ℝ) (hA : 1≤A) (hβ : 0<β)
    (b d : ℕ→ℝ) (hb : p878zl_admissible A β p878zk_flat b)
    (hd : p878zl_admissible A β p878zk_flat d) :
    originality02_KDist R b d = p878zl_dataDist R p878zk_flat b p878zk_flat d := by
  unfold originality02_KDist p878zl_dataDist
  apply tsum_congr
  intro r
  simp [p878zl_dataTerm,p878zl_dataQ,originality02_flat_semi_Q A β hA hβ b hb r,
    originality02_flat_semi_Q A β hA hβ d hd r]

theorem originality02_no_K_holder (A β R p H α : ℝ)
    (hA : 1≤A) (hβ : 0<β) (hβA : β<A) (hR : 0<R)
    (hp : 0≤p) (hH : 0≤H) (hα : p/2<α) :
    ¬ (∀ b d : ℕ→ℝ, p878zl_admissible A β p878zk_flat b →
      p878zl_admissible A β p878zk_flat d →
      p878zl_paramDist (p878zm_fact p) (p878zm_fact p) p878zk_flat b p878zk_flat d
         ≤ H*(max 0 (originality02_KDist R b d))^α) := by
  intro h
  apply originality02_no_edge_fact_holder A β R p H α hA hβ hβA hR hp hH hα
  refine ⟨p878zm_holder_monotone H α hH (by linarith),?_⟩
  intro b d hb hd
  rw [←originality02_KDist_eq A β R hA hβ b d hb hd]
  exact h b d hb hd

theorem originality02_no_K_local (A β R : ℝ) (hA : 1≤A) (hβ : 0<β) (hβA : β<A) (hR : 0≤R) :
    ¬ (∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ b : ℕ→ℝ,
      p878zl_admissible A β p878zk_flat b → originality02_KDist R b (p878zl_baseEdge β)<δ →
      p878zl_paramDist (fun _=>1) (fun _=>1) p878zk_flat b p878zk_flat (p878zl_baseEdge β)<ε) := by
  intro h
  apply originality02_no_edge_local A β R hA hβ hβA hR
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro b hb hd
  apply hh b hb
  rwa [originality02_KDist_eq A β R hA hβ b _ hb (p878zl_flat_admissible A β hA hβA.le)]

end
end Lanzarini
