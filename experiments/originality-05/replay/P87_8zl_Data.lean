import P87_8zj_SemiInfinite
import P87_8zk_Convergence
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology

-- a(0)=0 fixes the gauge. b(n+1) is the edge joining n to n+1;
-- b(0), unused physically, is included in the bounds only for convenience.
def p878zl_admissible (A β : ℝ) (a b : ℕ → ℝ) : Prop :=
  a 0=0 ∧ (∀ n, |a n| ≤ A) ∧ (∀ n, β ≤ b n ∧ b n ≤ A)

def p878zl_dataK (a b c d : ℕ → ℝ) (r : ℕ) : ℝ :=
  p878ze_KCoeff a b r-p878ze_KCoeff c d r
def p878zl_dataQ (a b c d : ℕ → ℝ) (r : ℕ) : ℝ :=
  p878ze_QCoeff a b r-p878ze_QCoeff c d r
def p878zl_dataTerm (R : ℝ) (a b c d : ℕ → ℝ) (r : ℕ) : ℝ :=
  (|p878zl_dataK a b c d r|+|p878zl_dataQ a b c d r|)*R^r
def p878zl_dataDist (R : ℝ) (a b c d : ℕ → ℝ) : ℝ :=
  ∑' r : ℕ, p878zl_dataTerm R a b c d r

theorem p878zl_edge_abs (A β : ℝ) (hβ : 0 < β) (a b : ℕ → ℝ)
    (h : p878zl_admissible A β a b) (n : ℕ) : |b n| ≤ A := by
  rw [abs_of_pos (hβ.trans_le (h.2.2 n).1)]
  exact (h.2.2 n).2

theorem p878zl_growth (A : ℝ) (hA : 0 ≤ A) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ A) (n : ℕ) : |f n| ≤ A*((n:ℝ)+1) := by
  have hn : (0:ℝ) ≤ n := by positivity
  exact (hf n).trans (le_mul_of_one_le_right hA (by linarith))

-- The cut identifies the actual semi-infinite germ, not a surrogate.
theorem p878zl_cut (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b : ℕ → ℝ) (h : p878zl_admissible A β a b)
    (M : ℕ) (z : Fin M) (hz : z.val=0) (r : ℕ) (hr : r+1 < M) :
    p878ze_KCoeff a b r = p878zd_Kcoeff M (fun i => a i.val) (p878_finB M b) z r ∧
    p878ze_QCoeff a b r = p878za_scalarTaylorCoefficient M (fun i => a i.val) (p878_finB M b) z r := by
  have hA0 : 0 < A := by linarith
  have hR : 0 < 1/(6*A) := by positivity
  have hCR : 3*A*(1/(6*A)) < 1 := by field_simp; linarith
  have hh := p878zg_cut_coefficients a b M z hz A (1/(6*A)) hA0 hR hCR
    (p878zl_growth A hA0.le a h.2.1) (p878zl_growth A hA0.le b (p878zl_edge_abs A β hβ a b h)) r hr
  simpa [h.1] using hh

-- Uniform whole-sequence bound, from the certified factorial Lipschitz lemmas.
theorem p878zl_semi_diff_bound (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (r : ℕ) :
    |p878zl_dataK a b c d r| ≤ p878zi_FK A r*(2*A) ∧
    |p878zl_dataQ a b c d r| ≤ p878zi_FQ A r*(2*A) := by
  let M := r+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a' : Fin M → ℝ := fun i => a i.val
  let c' : Fin M → ℝ := fun i => c i.val
  let b' := p878_finB M b
  let d' := p878_finB M d
  have hba := p878zl_edge_abs A β hβ a b ha
  have hda := p878zl_edge_abs A β hβ c d hc
  have hae (i : Fin M) : |a' i-c' i| ≤ 2*A := by
    have hh := abs_sub_le (a i.val) 0 (c i.val)
    simp only [sub_zero,zero_sub,abs_neg] at hh
    dsimp [a',c']; linarith [ha.2.1 i.val,hc.2.1 i.val]
  have hbe (i : Fin M) : |b' i-d' i| ≤ 2*A := by
    have hh := abs_sub_le (b (i.val+1)) 0 (d (i.val+1))
    simp only [sub_zero,zero_sub,abs_neg] at hh
    dsimp [b',d',p878_finB]; linarith [hba (i.val+1),hda (i.val+1)]
  obtain ⟨hk,hq⟩ := p878zl_cut A β hA hβ a b ha M z rfl r (by dsimp [M]; omega)
  obtain ⟨hk',hq'⟩ := p878zl_cut A β hA hβ c d hc M z rfl r (by dsimp [M]; omega)
  unfold p878zl_dataK p878zl_dataQ
  rw [hk,hk',hq,hq']
  exact ⟨p878zi_K_factorial_lipschitz a' c' b' d' A (2*A) hA (by linarith) (fun i => ha.2.1 i.val) (fun i => hc.2.1 i.val)
      (fun i => hba (i.val+1)) (fun i => hda (i.val+1)) hae hbe z rfl r,
    p878zi_Q_factorial_lipschitz a' c' b' d' A (2*A) hA (by linarith) (fun i => ha.2.1 i.val) (fun i => hc.2.1 i.val)
      (fun i => hba (i.val+1)) (fun i => hda (i.val+1)) hae hbe z rfl r⟩

-- A conservative entire majorant absorbs the polynomial factors.
def p878zl_majorant (A R : ℝ) (r : ℕ) : ℝ :=
  (2*A*(1+A))*((24*A*R)^r/(r.factorial:ℝ))

theorem p878zl_majorant_summable (A R : ℝ) : Summable (p878zl_majorant A R) :=
  (Real.summable_pow_div_factorial (24*A*R)).mul_left (2*A*(1+A))

theorem p878zl_term_bound (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (r : ℕ) :
    p878zl_dataTerm R a b c d r ≤ p878zl_majorant A R r := by
  obtain ⟨hk,hq⟩ := p878zl_semi_diff_bound A β hA hβ a b c d ha hc r
  have hr : ((r:ℝ)+1) ≤ (2:ℝ)^r := by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=r)))
  have hr0 : (r:ℝ) ≤ (2:ℝ)^r := by linarith
  have hK : (r:ℝ)^2 ≤ ((2:ℝ)^r)^2 := by gcongr
  have hQ : (r:ℝ)*((r+1:ℕ):ℝ) ≤ ((2:ℝ)^r)^2 := by
    rw [pow_two]
    push_cast
    gcongr
  unfold p878zl_dataTerm
  calc
    _ ≤ (p878zi_FK A r*(2*A)+p878zi_FQ A r*(2*A))*R^r :=
      mul_le_mul_of_nonneg_right (add_le_add hk hq) (by positivity)
    _ ≤ (((2:ℝ)^r/(r.factorial:ℝ)*((2:ℝ)^r)^2*(3*A)^r)*(2*A)+
         ((2:ℝ)^r/(r.factorial:ℝ)*((2:ℝ)^r)^2*A*(3*A)^r)*(2*A))*R^r := by
      unfold p878zi_FK p878zi_FQ
      have hh : (2:ℝ)^r/(r.factorial:ℝ)*(r:ℝ)*((r+1:ℕ):ℝ) =
          (2:ℝ)^r/(r.factorial:ℝ)*((r:ℝ)*((r+1:ℕ):ℝ)) := by ring
      rw [hh]
      gcongr
    _ = _ := by
      unfold p878zl_majorant
      have hp : ((2:ℝ)^r)^2 = (4:ℝ)^r := by rw [pow_two,←mul_pow]; norm_num
      rw [hp,show (24*A*R)=(2*4*(3*A)*R) by ring]
      simp only [mul_pow]
      ring

theorem p878zl_data_summable (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    Summable (p878zl_dataTerm R a b c d) :=
  Summable.of_nonneg_of_le (fun _ => by unfold p878zl_dataTerm; positivity)
    (p878zl_term_bound A β R hA hβ hR a b c d ha hc) (p878zl_majorant_summable A R)

theorem p878zl_data_nonneg (R : ℝ) (hR : 0 ≤ R) (a b c d : ℕ → ℝ) :
    0 ≤ p878zl_dataDist R a b c d := tsum_nonneg (fun _ => by unfold p878zl_dataTerm; positivity)

theorem p878zl_data_cell (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (r : ℕ) :
    |p878zl_dataK a b c d r| *R^r ≤ p878zl_dataDist R a b c d ∧
    |p878zl_dataQ a b c d r| *R^r ≤ p878zl_dataDist R a b c d := by
  have hs := p878zl_data_summable A β R hA hβ hR a b c d ha hc
  have h := hs.le_tsum r (fun n hn => by unfold p878zl_dataTerm; positivity)
  exact ⟨(mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)).trans h,
         (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)).trans h⟩

#print axioms p878zl_edge_abs
#print axioms p878zl_growth
#print axioms p878zl_cut
#print axioms p878zl_semi_diff_bound
#print axioms p878zl_majorant_summable
#print axioms p878zl_term_bound
#print axioms p878zl_data_summable
#print axioms p878zl_data_nonneg
#print axioms p878zl_data_cell
end
end Lanzarini
