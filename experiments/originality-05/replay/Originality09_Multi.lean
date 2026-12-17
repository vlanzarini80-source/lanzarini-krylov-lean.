import Originality08_Families
namespace Lanzarini.Originality09
open Originality05C Originality05D Originality06 Originality07 Originality08
noncomputable section

def tailChain (A : ℝ) (b : ℕ → ℝ) (k : ℕ) : ℕ → ℝ :=
  fun j => if j ≤ k then b j else A

theorem tailChain_admissible (A β : ℝ) (b : ℕ → ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hA : β ≤ A) (k : ℕ) :
    p878zl_admissible A β p878zk_flat (tailChain A b k) := by
  refine ⟨hb.1,hb.2.1,?_⟩
  intro j
  by_cases hj : j ≤ k
  · simpa [tailChain,hj] using hb.2.2 j
  · simp [tailChain,hj,hA]

-- Entire analytic norm, not a finite jet truncation.
theorem KDist_triangle (A β R : ℝ) (hβ : 0 < β) (hR : 0 ≤ R)
    (b c d : ℕ → ℝ) (hb : p878zl_admissible A β p878zk_flat b)
    (hc : p878zl_admissible A β p878zk_flat c) (hd : p878zl_admissible A β p878zk_flat d) :
    originality02_KDist R b d ≤ originality02_KDist R b c + originality02_KDist R c d := by
  let C := max 1 A
  have hC : 1 ≤ C := le_max_left _ _
  have hAC : A ≤ C := le_max_right _ _
  have up (v : ℕ → ℝ) (hv : p878zl_admissible A β p878zk_flat v) :
      p878zl_admissible C β p878zk_flat v :=
    ⟨hv.1,fun n => (hv.2.1 n).trans hAC,fun n => ⟨(hv.2.2 n).1,(hv.2.2 n).2.trans hAC⟩⟩
  let f (v w : ℕ → ℝ) (r : ℕ) := |p878zl_dataK p878zk_flat v p878zk_flat w r| *R^r
  have hs (v w : ℕ → ℝ) (hv : p878zl_admissible A β p878zk_flat v)
      (hw : p878zl_admissible A β p878zk_flat w) : Summable (f v w) :=
    (p878zl_channel_summable C β hC hβ _ _ _ _ (up v hv) (up w hw)).1 R hR
  have hterm (r : ℕ) : f b d r ≤ f b c r + f c d r := by
    dsimp [f,p878zl_dataK]
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by
      have hh := abs_sub_le (p878ze_KCoeff p878zk_flat b r) (p878ze_KCoeff p878zk_flat c r) (p878ze_KCoeff p878zk_flat d r)
      exact hh) (by positivity)
  have hh := (hs b d hb hd).tsum_le_tsum hterm ((hs b c hb hc).add (hs c d hc hd))
  rw [(hs b c hb hc).tsum_add (hs c d hc hd)] at hh
  exact hh

theorem tailChain_KDist_small (A β R : ℝ) (hβ : 0 < β) (hA : β ≤ A) (hR : 0 ≤ R)
    (b : ℕ → ℝ) (hb : p878zl_admissible A β p878zk_flat b) (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ k ≥ N, originality02_KDist R (tailChain A b k) b < e := by
  let C := max 1 A
  have hC : 1 ≤ C := le_max_left _ _
  have hAC : A ≤ C := le_max_right _ _
  have up (v : ℕ → ℝ) (hv : p878zl_admissible A β p878zk_flat v) :
      p878zl_admissible C β p878zk_flat v :=
    ⟨hv.1,fun n => (hv.2.1 n).trans hAC,fun n => ⟨(hv.2.2 n).1,(hv.2.2 n).2.trans hAC⟩⟩
  obtain ⟨N,hN⟩ := p878zl_tail_small C R hC hR e he
  refine ⟨N,?_⟩
  intro k hk
  have ht := up _ (tailChain_admissible A β b hb hA k)
  rw [originality02_KDist_eq C β R hC hβ _ _ ht (up b hb)]
  have hh := p878zl_data_tail C β R hC hβ hR _ _ _ _ ht (up b hb) k
    (fun n hn => rfl) (fun n hn => by simp [tailChain,hn])
  exact hh.trans_lt (hN k hk)

theorem weight_le_one (n : ℕ) : factWeight n ≤ 1 := by
  have h : (1:ℝ) ≤ n.factorial := by exact_mod_cast (Nat.factorial_pos n)
  unfold factWeight
  exact (div_le_one (by positivity)).mpr (by nlinarith)

theorem param_cell_lower (A β : ℝ) (hβ : 0 < β) (b d : ℕ → ℝ)
    (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d) (n : ℕ) :
    factWeight n*|b (n+1)-d (n+1)| ≤ p878zl_paramDist factWeight factWeight p878zk_flat b p878zk_flat d := by
  let C := max 1 A
  have hC : 1 ≤ C := le_max_left _ _
  have hAC : A ≤ C := le_max_right _ _
  have up (v : ℕ → ℝ) (hv : p878zl_admissible A β p878zk_flat v) :
      p878zl_admissible C β p878zk_flat v :=
    ⟨hv.1,fun j => (hv.2.1 j).trans hAC,fun j => ⟨(hv.2.2 j).1,(hv.2.2 j).2.trans hAC⟩⟩
  have hw : p878zl_weights 1 factWeight factWeight := ⟨by norm_num,fun j => ⟨factWeight_pos j,weight_le_one j⟩,fun j => ⟨factWeight_pos j,weight_le_one j⟩⟩
  exact ((p878zl_param_le_iff C β 1 hC hβ _ _ _ _ _ _ hw (up b hb) (up d hd) _).mp le_rfl).2 n

theorem param_ratio_le_best (A β R : ℝ) (hβ : 0 < β) (hA : β ≤ A) (hR : 1 < β*R)
    (b d : ℕ → ℝ) (hb : p878zl_admissible A β p878zk_flat b) (hd : p878zl_admissible A β p878zk_flat d)
    (hD : 0 < originality02_KDist R b d) :
    p878zl_paramDist factWeight factWeight p878zk_flat b p878zk_flat d /
      originality02_KDist R b d ≤ bestConstant A β R := by
  obtain ⟨C,hC,hv⟩ := physical_factorial_multibond A β R hβ hA hR
  unfold bestConstant
  apply le_csInf (show ({C : ℝ | 0 ≤ C ∧ validConstant A β R C}).Nonempty from ⟨C,hC,hv⟩)
  intro c hc
  apply (div_le_iff₀ hD).mpr
  unfold p878zl_paramDist
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  unfold p878zl_paramTerm
  apply max_le
  · simp only [sub_self,abs_zero,mul_zero]
    exact mul_nonneg hc.1 hD.le
  · exact hc.2 b d hb hd n

def scaledRatio (β R : ℝ) (b d : ℕ → ℝ) : ℝ :=
  (β*R-1)^2 * (p878zl_paramDist factWeight factWeight p878zk_flat b p878zk_flat d /
    originality02_KDist R b d)

-- A full-height infinite tail is compatible with asymptotic extremality.
-- The cutoff may be arbitrarily far beyond the active near-critical bond.
set_option maxHeartbeats 1400000 in
theorem infinite_tail_extremizers (A β : ℝ) (hβ : 0 < β) (hA : β < A) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ R : ℝ, 1 < β*R → β*R-1 ≤ δ →
      ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧ depth (β*R-1) 0+1 ≤ k ∧
        ∀ j ≥ k, let b := tailChain A (family A β R 0) j
          p878zl_admissible A β p878zk_flat b ∧
          b (depth (β*R-1) 0+1) = amplitude A β (β*R-1) ∧
          (∀ i > j, b i = A) ∧
          0 < originality02_KDist R b (baseChain β) ∧
          |scaledRatio β R b (baseChain β)-β/Real.exp 2| < ε := by
  intro ε hε
  let L := β/Real.exp 2
  have hL : 0 < L := by dsimp [L]; positivity
  let e := min (1:ℝ) (ε/4)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  let η := min (1/2:ℝ) (ε/(4*(L+1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η*(L+1) ≤ ε/4 := by
    have hh := (le_div_iff₀ (show 0<4*(L+1) by positivity)).mp (min_le_right (1/2:ℝ) (ε/(4*(L+1))))
    change η*(4*(L+1)) ≤ ε at hh
    linarith
  obtain ⟨δ0,hδ0,h0⟩ := two_extremizing_families A β hβ hA e he
  obtain ⟨δ1,hδ1,h1⟩ := bestConstant_exact_limit A β hβ hA (ε/4) (by positivity)
  refine ⟨min δ0 δ1,lt_min hδ0 hδ1,?_⟩
  intro R hR hu M
  let u := β*R-1
  let m := depth u 0
  let a := amplitude A β u
  let v := family A β R 0
  let d := baseChain β
  let D := originality02_KDist R v d
  let W := factWeight m*(a-β)
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hR0 : 0 < R := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hβ.le h; linarith
  obtain ⟨ha,haA,haU⟩ := amplitude_box A β u hβ hA hu0
  have hW : 0 < W := mul_pos (factWeight_pos m) (sub_pos.mpr ha)
  obtain ⟨hv,hd,hD,hQ⟩ := (h0 R hR (hu.trans (min_le_left _ _))).2 0 (by omega)
  change 0 < D at hD
  have hp : p878zl_paramDist factWeight factWeight p878zk_flat v p878zk_flat d = W :=
    bump_paramDist_exact a β ha m
  change |u^2*(p878zl_paramDist factWeight factWeight p878zk_flat v p878zk_flat d / D)-L| < e at hQ
  rw [hp] at hQ
  change |u^2*(W/D)-L| < e at hQ
  have hQlo := (abs_lt.mp hQ).1
  have hQhi := (abs_lt.mp hQ).2
  have he1 : e ≤ 1 := min_le_left _ _
  have he4 : e ≤ ε/4 := min_le_right _ _
  have hQ1 : u^2*(W/D) ≤ L+1 := by linarith
  obtain ⟨N,hN⟩ := tailChain_KDist_small A β R hβ hA.le hR0.le v hv (η*D) (mul_pos hη hD)
  let k := max (max N (m+1)) M
  refine ⟨k,le_max_right _ _,?_,?_⟩
  · change m+1 ≤ k
    exact (le_max_right N (m+1)).trans (le_max_left (max N (m+1)) M)
  intro j hj
  let b := tailChain A v j
  let E := originality02_KDist R b d
  let P := p878zl_paramDist factWeight factWeight p878zk_flat b p878zk_flat d
  have hjm : m+1 ≤ j := by dsimp [k] at hj; omega
  have hjN : N ≤ j := by dsimp [k] at hj; omega
  have hb := tailChain_admissible A β v hv hA.le j
  have hbmain : b (m+1)=a := by
    change tailChain A v j (m+1)=a
    rw [tailChain,if_pos hjm]
    change bumpChain a β m (m+1)=a
    simp [bumpChain]
  have hPlow : W ≤ P := by
    have hh := param_cell_lower A β hβ b d hb hd m
    rw [hbmain] at hh
    change factWeight m * |a-β| ≤ P at hh
    rw [abs_of_pos (sub_pos.mpr ha)] at hh
    exact hh
  have hEup : E ≤ (1+η)*D := by
    have h := KDist_triangle A β R hβ hR0.le b v d hb hv hd
    have hh := hN j hjN
    change originality02_KDist R b v < η*D at hh
    change E ≤ originality02_KDist R b v + D at h
    linarith
  obtain ⟨C,hC,hCbound⟩ := physical_factorial_multibond A β R hβ hA.le hR
  have hWE : W ≤ C*E := by
    have hh := hCbound b d hb hd m
    rw [hbmain] at hh
    change factWeight m * |a-β| ≤ C*E at hh
    rw [abs_of_pos (sub_pos.mpr ha)] at hh
    exact hh
  have hE : 0 < E := by
    by_contra! h
    exact (not_le_of_gt hW) (hWE.trans (mul_nonpos_of_nonneg_of_nonpos hC h))
  have hratio : W/((1+η)*D) ≤ P/E := by
    apply (div_le_div_iff₀ (by positivity) hE).mpr
    calc
      W*E ≤ W*((1+η)*D) := mul_le_mul_of_nonneg_left hEup hW.le
      _ ≤ P*((1+η)*D) := mul_le_mul_of_nonneg_right hPlow (by positivity)
  have hscaled := mul_le_mul_of_nonneg_left hratio (sq_nonneg u)
  have heq : u^2*(W/((1+η)*D)) = (u^2*(W/D))/(1+η) := by
    field_simp [hD.ne',show 1+η ≠ 0 by positivity]
    <;> ring
  rw [heq] at hscaled
  have hlow : L-ε < u^2*(P/E) := by
    have hloss : η*(u^2*(W/D)) ≤ ε/4 :=
      (mul_le_mul_of_nonneg_left hQ1 hη.le).trans hη'
    have hlow' : u^2*(W/D)-ε/4 ≤ (u^2*(W/D))/(1+η) := by
      apply (le_div_iff₀ (by positivity : 0<1+η)).mpr
      nlinarith only [hloss, mul_nonneg hη.le hε.le]
    linarith
  have hhi := mul_le_mul_of_nonneg_left (param_ratio_le_best A β R hβ hA.le hR b d hb hd hE) (sq_nonneg u)
  have hh := (abs_lt.mp (h1 R hR (hu.trans (min_le_right _ _)))).2
  refine ⟨hb,hbmain,fun i hi => by simp [b,tailChain,not_le_of_gt hi],hE,?_⟩
  change |u^2*(P/E)-L| < ε
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms tailChain_admissible
#print axioms KDist_triangle
#print axioms tailChain_KDist_small
#print axioms weight_le_one
#print axioms param_cell_lower
#print axioms param_ratio_le_best
#print axioms infinite_tail_extremizers
end
end Lanzarini.Originality09
