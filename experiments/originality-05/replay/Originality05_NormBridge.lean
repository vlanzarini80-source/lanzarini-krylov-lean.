import Originality02_KOnly
namespace Lanzarini
noncomputable section

-- The actual K-only observation norm from ORIGINALITY-02/04 controls every raw jet,
-- at every nonnegative observation radius, with the exact Taylor factorial.
-- The analytic derivative identification itself uses a possibly smaller local disk.
theorem originality05_KDist_controls_raw (A β R : ℝ) (hβ : 0<β) (hR : 0≤R)
    (b d : ℕ→ℝ) (hb : p878zl_admissible A β p878zk_flat b)
    (hd : p878zl_admissible A β p878zk_flat d) (p : ℕ) :
    |iteratedDeriv (2*p) (p878ze_K p878zk_flat b) 0 -
      iteratedDeriv (2*p) (p878ze_K p878zk_flat d) 0| *R^(2*p)/((2*p).factorial:ℝ)
      ≤ originality02_KDist R b d := by
  let C := max 1 A
  have hC1 : 1≤C := le_max_left _ _
  have hC0 : 0<C := by linarith
  have hAC : A≤C := le_max_right _ _
  have hb' : p878zl_admissible C β p878zk_flat b :=
    ⟨hb.1,fun n => (hb.2.1 n).trans hAC,fun n => ⟨(hb.2.2 n).1,(hb.2.2 n).2.trans hAC⟩⟩
  have hd' : p878zl_admissible C β p878zk_flat d :=
    ⟨hd.1,fun n => (hd.2.1 n).trans hAC,fun n => ⟨(hd.2.2 n).1,(hd.2.2 n).2.trans hAC⟩⟩
  have hrad : 0 < 1/(6*C) := by positivity
  have hCR : 3*C*(1/(6*C)) < 1 := by field_simp; linarith
  have hjetb := (p878ze_KQ_analytic_jet p878zk_flat b C (1/(6*C)) hC0 hrad hCR
    (p878zl_growth C hC0.le _ hb'.2.1)
    (p878zl_growth C hC0.le b (p878zl_edge_abs C β hβ _ _ hb'))).2.2.1
  have hjetd := (p878ze_KQ_analytic_jet p878zk_flat d C (1/(6*C)) hC0 hrad hCR
    (p878zl_growth C hC0.le _ hd'.2.1)
    (p878zl_growth C hC0.le d (p878zl_edge_abs C β hβ _ _ hd'))).2.2.1
  have hcell := (p878zl_data_cell C β R hC1 hβ hR _ _ _ _ hb' hd' (2*p)).1
  rw [←originality02_KDist_eq C β R hC1 hβ b d hb' hd'] at hcell
  unfold p878zl_dataK at hcell
  rw [hjetb (2*p),hjetd (2*p),←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ ((2*p).factorial:ℝ) by positivity)] at hcell
  calc
    _ = (|iteratedDeriv (2*p) (p878ze_K p878zk_flat b) 0 -
      iteratedDeriv (2*p) (p878ze_K p878zk_flat d) 0| /((2*p).factorial:ℝ))*R^(2*p) := by ring
    _ ≤ _ := hcell

#print axioms originality05_KDist_controls_raw
end
end Lanzarini
