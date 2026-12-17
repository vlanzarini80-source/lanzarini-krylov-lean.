import Originality08_Scalar
import Originality08_Uniform
namespace Lanzarini.Originality08
open Originality05C Originality05D Originality06 Originality07
noncomputable section

def amplitude (A β u : ℝ) : ℝ := β + min ((A-β)/2) (β*u)

def scaledBump (a β R : ℝ) (m : ℕ) : ℝ :=
  (β*R-1)^2 * (factWeight m*(a-β) /
    originality02_KDist R (bumpChain a β m) (baseChain β))

def family (A β R : ℝ) (s : ℕ) : ℕ → ℝ :=
  bumpChain (amplitude A β (β*R-1)) β (depth (β*R-1) s)

theorem amplitude_box (A β u : ℝ) (hβ : 0 < β) (hA : β < A) (hu : 0 < u) :
    β < amplitude A β u ∧ amplitude A β u ≤ A ∧ amplitude A β u ≤ β*(1+u) := by
  unfold amplitude
  have hp := lt_min (show 0 < (A-β)/2 by linarith) (mul_pos hβ hu)
  exact ⟨by linarith, by linarith [min_le_left ((A-β)/2) (β*u)],
    by linarith [min_le_right ((A-β)/2) (β*u)]⟩

-- The full physical weighted sup is exactly the single nonzero weighted bond.
theorem bump_paramDist_exact (a β : ℝ) (ha : β < a) (m : ℕ) :
    p878zl_paramDist factWeight factWeight p878zk_flat (bumpChain a β m)
      p878zk_flat (baseChain β) = factWeight m*(a-β) := by
  let W := factWeight m*(a-β)
  have hW : 0 < W := mul_pos (factWeight_pos m) (sub_pos.mpr ha)
  have hterm (n : ℕ) : p878zl_paramTerm factWeight factWeight p878zk_flat (bumpChain a β m)
      p878zk_flat (baseChain β) n = if n = m then W else 0 := by
    by_cases hn : n=m
    · subst n
      simp [p878zl_paramTerm,bumpChain,baseChain,W,abs_of_pos (sub_pos.mpr ha),max_eq_right hW.le]
    · have hne : n+1 ≠ m+1 := by omega
      simp [p878zl_paramTerm,bumpChain,baseChain,hn,hne]
  have hbd : BddAbove (Set.range (p878zl_paramTerm factWeight factWeight p878zk_flat (bumpChain a β m)
      p878zk_flat (baseChain β))) := by
    refine ⟨W,?_⟩
    rintro _ ⟨n,rfl⟩
    rw [hterm]
    split <;> linarith
  apply le_antisymm
  · unfold p878zl_paramDist
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    rw [hterm]
    split <;> linarith
  · unfold p878zl_paramDist
    have hh := le_csSup hbd (Set.mem_range_self m)
    simpa [hterm] using hh

-- Uniformly over amplitude and depth in the critical window, the actual
-- physical ratio converges to the sharp coefficient. No C_opt premise.
set_option maxHeartbeats 1200000 in
theorem extremizing_window (A β : ℝ) (hβ : 0 < β) (hA : β < A) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ R : ℝ, 1 < β*R → β*R-1 ≤ δ →
      ∀ a : ℝ, β < a → a ≤ A → a ≤ β*(1+(β*R-1)) →
      ∀ m : ℕ, 1-2*(β*R-1) ≤ ((m:ℝ)+1)*(β*R-1) →
      ((m:ℝ)+1)*(β*R-1) ≤ 1 →
      0 < originality02_KDist R (bumpChain a β m) (baseChain β) ∧
        |scaledBump a β R m - β/Real.exp 2| < ε := by
  intro ε hε
  let L := β/Real.exp 2
  have hL : 0 < L := by dsimp [L]; positivity
  let η := min (1/16:ℝ) (ε/(16*(L+1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη16 : η ≤ 1/16 := min_le_left _ _
  have hηε := (le_div_iff₀ (by positivity : 0 < 16*(L+1))).mp
    (min_le_right (1/16:ℝ) (ε/(16*(L+1))))
  change η*(16*(L+1)) ≤ ε at hηε
  have hLη : 7*L*η < ε := by nlinarith
  let T := (A/β)^2
  have hA0 : 0 < A := hβ.trans hA
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨N,hN⟩ := bump_norm_uniform A β (η/T) hβ hA.le (by positivity)
  let δ := min η (1/(8*((N:ℝ)+1)))
  have hδ : 0 < δ := lt_min hη (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro R hR huδ a ha haA haU m hlo hhi
  let u := β*R-1
  have hu : 0 < u := by dsimp [u]; linarith
  change u ≤ δ at huδ
  have huη : u ≤ η := huδ.trans (min_le_left _ _)
  have hu8 : u ≤ 1/8 := by linarith
  have huN : u ≤ 1/(8*((N:ℝ)+1)) := huδ.trans (min_le_right _ _)
  have hR0 : 0 < R := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hβ.le h; linarith
  have hR2 : (β*R)^2 ≤ 3/2 := by
    have h1 : β*R ≤ 9/8 := by dsimp [u] at hu8; linarith
    nlinarith [mul_nonneg (show 0 ≤ 9/8-β*R by linarith) (show 0 ≤ 9/8+β*R by linarith)]
  change 1-2*u ≤ ((m:ℝ)+1)*u at hlo
  change ((m:ℝ)+1)*u ≤ 1 at hhi
  have hmN : N ≤ m+1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8*((N:ℝ)+1))).mp huN
    by_contra! h
    have hc : (m:ℝ)+1 ≤ N := by exact_mod_cast (show m+1 ≤ N by omega)
    have hmul := mul_le_mul_of_nonneg_right hc hu.le
    nlinarith [mul_nonneg (show 0 ≤ (N:ℝ) by positivity) hu.le]
  let D := originality02_KDist R (bumpChain a β m) (baseChain β)
  let W := factWeight m*(a-β)
  let G := gain β R m
  let F := (1+η)*(a+β)
  have ha0 : 0 < a := hβ.trans ha
  have hW : 0 < W := mul_pos (factWeight_pos m) (sub_pos.mpr ha)
  have hG : 0 < G := gain_pos β R hβ hR0 m
  have hF : 0 < F := by dsimp [F]; positivity
  have hsum : 0 < a+β := by positivity
  have hnorm := hN a ha.le haA R hR0 hR2 m hmN
  change D*G ≤ (1+T*(η/T))*(factWeight m*(a^2-β^2)) at hnorm
  have he : T*(η/T)=η := by field_simp
  rw [he] at hnorm
  have hnorm' : D*G ≤ W*F := by convert hnorm using 1 <;> dsimp [W,F] <;> ring
  have hdiag := bump_norm_diag_lower a β R hβ ha.le hR0 m
  have hdiag' : W*(a+β) ≤ D*G := by convert hdiag using 1 <;> dsimp [W] <;> ring
  have hD : 0 < D := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h hG.le
    exact (not_le_of_gt (mul_pos hW hsum)) (hdiag'.trans hh)
  have hqlo : G/F ≤ W/D := (div_le_div_iff₀ hF hD).mpr (by nlinarith only [hnorm'])
  have hqhi : W/D ≤ G/(a+β) := (div_le_div_iff₀ hD hsum).mpr (by nlinarith only [hdiag'])
  have hGlo := gain_window_lower β R hR (show β*R-1 ≤ 1/8 from hu8) m hlo hhi
  rw [scalarGain_eq] at hGlo
  change β^2*(2*(1-2*u)^2-u)/Real.exp 2 ≤ u^2*G at hGlo
  have hGhi := gain_sharp_upper β R hR m
  rw [scalarGain_eq] at hGhi
  change G ≤ 2*β^2*(β*R)^2/(Real.exp 2*u^2) at hGhi
  have hGhi' : u^2*G ≤ 2*β^2*(β*R)^2/Real.exp 2 := by
    have hh := mul_le_mul_of_nonneg_left hGhi (sq_nonneg u)
    have hx : u^2*(2*β^2*(β*R)^2/(Real.exp 2*u^2)) = 2*β^2*(β*R)^2/Real.exp 2 := by
      field_simp [hu.ne']
    rwa [hx] at hh
  have hZ : (β*R)^2 ≤ (1+η)^2 := by
    apply pow_le_pow_left₀ (by linarith) _ _
    dsimp [u] at huη
    linarith
  have hZ' : (β*R)^2 ≤ 1+3*η := hZ.trans (by nlinarith [mul_nonneg hη.le (show 0 ≤ 1-η by linarith)])
  have hU : u^2*(W/D) ≤ L*(1+3*η) := by
    calc
      _ ≤ u^2*(G/(a+β)) := mul_le_mul_of_nonneg_left hqhi (sq_nonneg u)
      _ = (u^2*G)/(a+β) := by ring
      _ ≤ (2*β^2*(β*R)^2/Real.exp 2)/(a+β) := div_le_div_of_nonneg_right hGhi' hsum.le
      _ ≤ (2*β^2*(β*R)^2/Real.exp 2)/(2*β) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = L*(β*R)^2 := by dsimp [L]; field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ' hL.le
  have haU' : a+β ≤ β*(2+η) := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add_left huη 1) hβ.le
    change a ≤ β*(1+u) at haU
    linarith
  have hFupper : F ≤ 2*β*(1+2*η) := by
    dsimp [F]
    calc
      _ ≤ (1+η)*(β*(2+η)) := mul_le_mul_of_nonneg_left haU' (by positivity)
      _ ≤ _ := by
        have hh : (1+η)*(2+η) ≤ 2*(1+2*η) := by
          nlinarith [mul_nonneg hη.le (show 0 ≤ 1-η by linarith)]
        nlinarith only [mul_le_mul_of_nonneg_left hh hβ.le]
  have hnumer : 2*(1-5*η) ≤ 2*(1-2*u)^2-u := by nlinarith [sq_nonneg u]
  have hnumpos : 0 ≤ 2*(1-5*η) := by linarith
  have hLow : L*(1-7*η) ≤ u^2*(W/D) := by
    calc
      _ ≤ L*((1-5*η)/(1+2*η)) := by
        apply mul_le_mul_of_nonneg_left _ hL.le
        apply (le_div_iff₀ (by positivity : 0 < 1+2*η)).mpr
        nlinarith [sq_nonneg η]
      _ = (β^2*(2*(1-5*η))/Real.exp 2)/(2*β*(1+2*η)) := by
        dsimp [L]; field_simp <;> ring
      _ ≤ (β^2*(2*(1-5*η))/Real.exp 2)/F :=
        div_le_div_of_nonneg_left (div_nonneg (mul_nonneg (sq_nonneg β) hnumpos) (by positivity)) hF hFupper
      _ ≤ (β^2*(2*(1-2*u)^2-u)/Real.exp 2)/F :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnumer (sq_nonneg β)) (by positivity)) hF.le
      _ ≤ (u^2*G)/F := div_le_div_of_nonneg_right hGlo hF.le
      _ = u^2*(G/F) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hqlo (sq_nonneg u)
  refine ⟨hD,?_⟩
  change |u^2*(W/D)-L| < ε
  exact abs_lt.mpr ⟨by nlinarith only [hLow,hLη],by nlinarith only [hU,hLη,mul_nonneg hL.le hη.le]⟩

-- Same amplitude, distinct physical support. Both ratios approach the exact same limit.
set_option maxHeartbeats 800000 in
theorem two_extremizing_families (A β : ℝ) (hβ : 0 < β) (hA : β < A) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ R : ℝ, 1 < β*R → β*R-1 ≤ δ →
      family A β R 0 ≠ family A β R 1 ∧
      (∀ s : ℕ, s ≤ 1 →
        p878zl_admissible A β p878zk_flat (family A β R s) ∧
        p878zl_admissible A β p878zk_flat (baseChain β) ∧
        0 < originality02_KDist R (family A β R s) (baseChain β) ∧
        |(β*R-1)^2 *
          (p878zl_paramDist factWeight factWeight p878zk_flat (family A β R s)
            p878zk_flat (baseChain β) /
            originality02_KDist R (family A β R s) (baseChain β)) - β/Real.exp 2| < ε) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := extremizing_window A β hβ hA ε hε
  refine ⟨min δ (1/8),lt_min hδ (by norm_num),?_⟩
  intro R hR huδ
  let u := β*R-1
  let a := amplitude A β u
  have hu : 0 < u := by dsimp [u]; linarith
  have hu8 : u ≤ 1/8 := huδ.trans (min_le_right _ _)
  obtain ⟨ha,haA,haU⟩ := amplitude_box A β u hβ hA hu
  have hne := depth_distinct u hu hu8
  constructor
  · intro he
    have hv := congrFun he (depth u 0+1)
    have hne' : depth u 0+1 ≠ depth u 1+1 := by omega
    change bumpChain a β (depth u 0) (depth u 0+1) =
      bumpChain a β (depth u 1) (depth u 0+1) at hv
    simp [bumpChain,hne] at hv
    exact ha.ne' hv
  · intro s hs
    let m := depth u s
    have hb0 := bump_admissible a β hβ ha.le m
    have hb : p878zl_admissible A β p878zk_flat (bumpChain a β m) :=
      ⟨hb0.1,fun n => (hb0.2.1 n).trans haA,fun n => ⟨(hb0.2.2 n).1,(hb0.2.2 n).2.trans haA⟩⟩
    have hd := base_admissible A β hβ hA.le
    obtain ⟨hl,hh⟩ := depth_window u hu hu8 s hs
    have hlo : 1-2*u ≤ ((m:ℝ)+1)*u := by dsimp [m]; nlinarith only [hl,hh]
    have hhi : ((m:ℝ)+1)*u ≤ 1 := by dsimp [m]; nlinarith only [hl,hh]
    obtain ⟨hD,hQ⟩ := h R hR (huδ.trans (min_le_left _ _)) a ha haA haU m hlo hhi
    refine ⟨hb,hd,hD,?_⟩
    change |(β*R-1)^2 * (p878zl_paramDist factWeight factWeight p878zk_flat (bumpChain a β m)
      p878zk_flat (baseChain β) / originality02_KDist R (bumpChain a β m) (baseChain β)) - β/Real.exp 2| < ε
    rw [bump_paramDist_exact a β ha m]
    exact hQ

#print axioms amplitude_box
#print axioms bump_paramDist_exact
#print axioms extremizing_window
#print axioms two_extremizing_families
end
end Lanzarini.Originality08
