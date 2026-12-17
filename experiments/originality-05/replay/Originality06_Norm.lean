import Originality05D_Final
namespace Lanzarini.Originality06
open Finset
open Originality05D Originality05C
noncomputable section

theorem finite_Kcoeff_odd {N : ℕ} (a b : Fin N→ℝ) (z : Fin N) (r : ℕ) (hr : Odd r) :
    p878zr_Kcoeff N a b z r=0 := by
  let S := ∑ k ∈ range (r+1), ∑ i : Fin N,
    (i.val:ℂ)*p878zr_phase k (r-k)*p878zr_U (p878zr_jacobi a b) z i k (r-k)
  have he : star S = -S := by
    unfold S
    rw [star_sum,←Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [star_sum,←Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    have hkr : k≤r := by have := mem_range.mp hk; omega
    have hs : (-1:ℂ)^(k+(r-k)) = -1 := by
      rw [show k+(r-k)=r by omega]
      obtain ⟨l,hl⟩ := hr
      rw [hl,pow_add,p878zt_sign_even]
      simp
    unfold p878zr_U
    simp only [star_mul,star_star,originality02_power_real, p878zt_phase_star]
    rw [hs]
    simp <;> ring
  change S.re=0
  have hh := congrArg Complex.re he
  simp [Complex.star_def] at hh
  linarith

theorem finite_Kcoeff_zero {N : ℕ} (a b : Fin N→ℝ) (z : Fin N) (hz : z.val=0) :
    p878zr_Kcoeff N a b z 0=0 := by
  unfold p878zr_Kcoeff
  simp only [Nat.zero_add,range_one,sum_singleton,Nat.sub_zero,p878zr_phase,p878zr_U,pow_zero]
  simp only [Matrix.one_apply]
  have he : ∀ i : Fin N, (i.val:ℂ) * (star (1 / (Nat.factorial 0:ℂ)) * (1 / (Nat.factorial 0:ℂ))) *
      (star (if i=z then 1 else 0 : ℂ) * (if i=z then 1 else 0 : ℂ))=0 := by
    intro i
    by_cases h : i=z
    · simp [h,hz]
    · simp [h]
  rw [sum_eq_zero (fun i _ => he i)]
  simp

theorem Kcoeff_odd_or_zero (A β : ℝ) (hβ : 0<β) (b : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (r : ℕ) (hr : Odd r ∨ r=0) :
    p878ze_KCoeff p878zk_flat b r=0 := by
  let C := max 1 A
  have hC : 1≤C := le_max_left _ _
  have hb' : p878zl_admissible C β p878zk_flat b :=
    ⟨hb.1,fun n => (hb.2.1 n).trans (le_max_right _ _),
      fun n => ⟨(hb.2.2 n).1,(hb.2.2 n).2.trans (le_max_right _ _)⟩⟩
  let z : Fin (r+2) := ⟨0,by omega⟩
  rw [(p878zl_cut C β hC hβ _ _ hb' (r+2) z rfl r (by omega)).1,p878zs_bridge_K_eq]
  rcases hr with h|h
  · exact finite_Kcoeff_odd _ _ _ _ h
  · subst r
    exact finite_Kcoeff_zero _ _ _ rfl

theorem rawGap_coeff (A β : ℝ) (hβ : 0<β) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b)
    (hd : p878zl_admissible A β p878zk_flat d) (q : ℕ) :
    p878zl_dataK p878zk_flat b p878zk_flat d (2*(q+1)) =
      rawGap b d q / ((2*(q+1)).factorial:ℝ) := by
  let C := max 1 A
  have hC0 : 0<C := by dsimp [C]; positivity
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
  unfold p878zl_dataK rawGap
  rw [hjetb,hjetd,sub_div]

def jetCell (R : ℝ) (b d : ℕ→ℝ) (q : ℕ) : ℝ :=
  |rawGap b d q| *R^(2*(q+1))/((2*(q+1)).factorial:ℝ)

theorem KDist_eq_jetSum (A β R : ℝ) (hβ : 0<β) (b d : ℕ→ℝ)
    (hb : p878zl_admissible A β p878zk_flat b)
    (hd : p878zl_admissible A β p878zk_flat d) :
    originality02_KDist R b d=∑' q, jetCell R b d q := by
  unfold originality02_KDist
  let f : ℕ→ℝ := fun r => |p878zl_dataK p878zk_flat b p878zk_flat d r| *R^r
  have hinj : Function.Injective (fun q : ℕ => 2*(q+1)) := by intro a b h; dsimp at h; omega
  have hs : Function.support f ⊆ Set.range (fun q : ℕ => 2*(q+1)) := by
    intro r hr
    by_contra hn
    have ho : Odd r ∨ r=0 := by
      obtain ⟨k,hk|hk⟩ := Nat.even_or_odd' r
      · by_cases hk0 : k=0
        · right; omega
        · exfalso; apply hn; exact ⟨k-1,by dsimp; omega⟩
      · left; exact ⟨k,by omega⟩
    apply hr
    simp [f,p878zl_dataK,Kcoeff_odd_or_zero A β hβ b hb r ho,
      Kcoeff_odd_or_zero A β hβ d hd r ho]
  change (∑' r,f r)=_
  rw [←hinj.tsum_eq hs]
  apply tsum_congr
  intro q
  unfold f jetCell
  rw [rawGap_coeff A β hβ b d hb hd q,abs_div,abs_of_nonneg (by positivity : 0≤((2*(q+1)).factorial:ℝ))]
  ring

#print axioms finite_Kcoeff_odd
#print axioms finite_Kcoeff_zero
#print axioms Kcoeff_odd_or_zero
#print axioms rawGap_coeff
#print axioms KDist_eq_jetSum
end
end Lanzarini.Originality06
