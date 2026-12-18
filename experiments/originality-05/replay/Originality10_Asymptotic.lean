import Originality10_Classification
import Originality10_DepthScalar
namespace Lanzarini.Originality10
open Filter Originality09
open scoped Topology
noncomputable section

-- Explicit sequential equivalence; the quantitative result does not require
-- that any finite-radius optimum be attained.
theorem physical_extremality_iff_factors (A β : ℝ) (hβ : 0<β) (hA : β≤A)
    (R : ℕ→ℝ) (b d : ℕ→ℕ→ℝ) (n : ℕ→ℕ)
    (hR : ∀ i, 1<β*R i)
    (hb : ∀ i, p878zl_admissible A β p878zk_flat (b i))
    (hd : ∀ i, p878zl_admissible A β p878zk_flat (d i))
    (hD : ∀ i, 0<originality02_KDist (R i) (b i) (d i))
    (hz : Tendsto (fun i => β*R i) atTop (𝓝 1)) :
    Tendsto (fun i => coordRatio β (R i) (b i) (d i) (n i)) atTop (𝓝 (β/Real.exp 2)) ↔
    Tendsto (fun i => gainFactor β (R i) (n i)) atTop (𝓝 1) ∧
    Tendsto (fun i => cellMass (R i) (b i) (d i) (n i)) atTop (𝓝 1) ∧
    Tendsto (fun i => pivotFactor β (b i) (d i) (n i)) atTop (𝓝 1) ∧
    Tendsto (fun i => bondFactor β (b i) (d i) (n i)) atTop (𝓝 1) := by
  let L := β/Real.exp 2
  have hL : 0<L := by dsimp [L]; positivity
  let G := fun i => gainFactor β (R i) (n i)
  let C := fun i => cellMass (R i) (b i) (d i) (n i)
  let P := fun i => pivotFactor β (b i) (d i) (n i)
  let S := fun i => bondFactor β (b i) (d i) (n i)
  let M := fun i => criticalScale β (R i)
  let Q := fun i => coordRatio β (R i) (b i) (d i) (n i)
  let F := fun i => G i*C i*P i*S i
  have hM : Tendsto M atTop (𝓝 L) := by
    dsimp [M,L,criticalScale]
    simpa using ((hz.pow 2).const_mul β).div_const (Real.exp 2)
  have herror : Tendsto (fun i => Q i-M i*F i) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro e he
    obtain ⟨δ,hδ,h⟩ := physical_product_approx A β (e/2) hβ hA (by positivity)
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hz δ hδ
    refine ⟨N,?_⟩
    intro i hi
    have hh := hN i hi
    rw [Real.dist_eq] at hh
    have hu : β*R i-1≤δ := (le_abs_self _).trans (le_of_lt hh)
    have hq := h (R i) (hR i) hu (b i) (d i) (hb i) (hd i) (hD i) (n i)
    rw [Real.dist_eq,sub_zero]
    dsimp [Q,M,F,G,C,P,S]
    have heq : criticalScale β (R i)*(gainFactor β (R i) (n i)*cellMass (R i) (b i) (d i) (n i)*
        pivotFactor β (b i) (d i) (n i)*bondFactor β (b i) (d i) (n i)) =
        criticalScale β (R i)*gainFactor β (R i) (n i)*cellMass (R i) (b i) (d i) (n i)*
        pivotFactor β (b i) (d i) (n i)*bondFactor β (b i) (d i) (n i) := by ring
    rw [heq]
    exact hq.trans_lt (by linarith)
  change Tendsto Q atTop (𝓝 L) ↔ Tendsto G atTop (𝓝 1) ∧ Tendsto C atTop (𝓝 1) ∧
    Tendsto P atTop (𝓝 1) ∧ Tendsto S atTop (𝓝 1)
  constructor
  · intro hQ
    have hMF : Tendsto (fun i => M i*F i) atTop (𝓝 L) := by
      convert hQ.sub herror using 1
      · ext i; ring
      · simp
    have hF : Tendsto F atTop (𝓝 1) := by
      have hh := hMF.div hM hL.ne'
      rw [div_self hL.ne'] at hh
      apply hh.congr'
      filter_upwards with i
      have hm : M i≠0 := by dsimp [M,criticalScale]; have := hR i; positivity
      change M i*F i/M i=F i
      exact mul_div_cancel_left₀ (F i) hm
    have hbnd (i : ℕ) := physical_factor_bounds A β (R i) hβ (hR i) (b i) (d i)
      (hb i) (hd i) (hD i) (n i)
    have hle (i : ℕ) : F i≤G i ∧ F i≤C i ∧ F i≤P i ∧ F i≤S i := by
      obtain ⟨hg,hc,hp,hs⟩ := hbnd i
      change G i∈Set.Icc (0:ℝ) 1 at hg
      change C i∈Set.Icc (0:ℝ) 1 at hc
      change P i∈Set.Icc (0:ℝ) 1 at hp
      change S i∈Set.Icc (0:ℝ) 1 at hs
      have hgc0 : 0≤G i*C i := mul_nonneg hg.1 hc.1
      have hgcp0 : 0≤G i*C i*P i := mul_nonneg hgc0 hp.1
      have hgc : G i*C i≤G i := by simpa using mul_le_mul_of_nonneg_left hc.2 hg.1
      have hcg : G i*C i≤C i := by simpa using mul_le_mul_of_nonneg_right hg.2 hc.1
      have hgcp : G i*C i*P i≤G i*C i := by simpa using mul_le_mul_of_nonneg_left hp.2 hgc0
      have hp' : G i*C i*P i≤P i := by simpa using mul_le_mul_of_nonneg_right (hgc.trans hg.2) hp.1
      have hall : F i≤G i*C i*P i := by dsimp [F]; simpa using mul_le_mul_of_nonneg_left hs.2 hgcp0
      have hs' : F i≤S i := by dsimp [F]; simpa using mul_le_mul_of_nonneg_right (hp'.trans hp.2) hs.1
      exact ⟨hall.trans (hgcp.trans hgc),hall.trans (hgcp.trans hcg),hall.trans hp',hs'⟩
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hF tendsto_const_nhds (fun i => (hle i).1) (fun i => (hbnd i).1.2),
      tendsto_of_tendsto_of_tendsto_of_le_of_le hF tendsto_const_nhds (fun i => (hle i).2.1) (fun i => (hbnd i).2.1.2),
      tendsto_of_tendsto_of_tendsto_of_le_of_le hF tendsto_const_nhds (fun i => (hle i).2.2.1) (fun i => (hbnd i).2.2.1.2),
      tendsto_of_tendsto_of_tendsto_of_le_of_le hF tendsto_const_nhds (fun i => (hle i).2.2.2) (fun i => (hbnd i).2.2.2.2)⟩
  · rintro ⟨hg,hc,hp,hs⟩
    have hF : Tendsto F atTop (𝓝 1) := by simpa [F] using ((hg.mul hc).mul hp).mul hs
    have hMF : Tendsto (fun i => M i*F i) atTop (𝓝 L) := by simpa using hM.mul hF
    convert herror.add hMF using 1
    · ext i; ring
    · simp

#print axioms physical_extremality_iff_factors
end
end Lanzarini.Originality10
