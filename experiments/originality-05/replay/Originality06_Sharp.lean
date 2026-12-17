import Originality06_Column
import Originality06_Scale
import Originality06_Cell
import Originality06_Upper
namespace Lanzarini.Originality06
open Finset
open Originality05C Originality05D
noncomputable section

-- Full infinite observation norm, not a truncated Taylor approximation.
theorem bump_norm_upper (A β : ℝ) (hβ : 0 < β) (hA : β ≤ A) :
    ∃ N : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ R : ℝ, 0 < R → (β*R)^2 ≤ 3/2 → ∀ m : ℕ, N ≤ m+1 →
      originality02_KDist R (bumpChain A β m) (baseChain β)*gain β R m ≤ M*(A/β)^2*(factWeight m*(A^2-β^2)) := by
  let T := (A/β)^2
  have hT : 1 ≤ T := by
    have hh : 1 ≤ A/β := (le_div_iff₀ hβ).mpr (by simpa using hA)
    dsimp [T]
    nlinarith
  obtain ⟨N,B,hB,hcol⟩ := column_majorant T hT
  refine ⟨N,2+10*B,by linarith,?_⟩
  intro R hR hR2 m hm
  let b := bumpChain A β m
  let d := baseChain β
  let X := factWeight m*(A^2-β^2)
  have hX : 0 ≤ X := mul_nonneg (factWeight_pos m).le (by nlinarith)
  let f : ℕ→ℝ := fun q => jetCell R b d q*gain β R m
  let g : ℕ→ℝ := fun k => T*X*((1/2:ℝ)^k+B*(9/10:ℝ)^k)
  have hf0 : ∀ q, 0 ≤ f q := by
    intro q
    dsimp [f]
    exact mul_nonneg (by unfold jetCell; positivity) (gain_pos β R hβ hR m).le
  have hgsum : HasSum g (T*X*(2+10*B)) := by
    have h1 := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
    have h2 := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (9/10:ℝ) < 1)
    convert (h1.add (h2.mul_left B)).mul_left (T*X) using 1 <;> norm_num [mul_comm B]
  have hfg (k : ℕ) : f (k+m) ≤ g k := by
    by_cases hk : k=0
    · subst k
      have hh := bump_cell_diag A β R hβ hA hR m
      dsimp [f,g]
      simp only [zero_add,pow_zero,mul_one]
      exact hh.trans (le_mul_of_one_le_right (mul_nonneg (by positivity) hX) (by linarith))
    · have htail := bump_cell_tail A β R hβ hA hR m k (by omega)
      have hrow := hcol (m+1) hm k (by omega)
      have hbase : (β*R)^(2*k) ≤ (3/2:ℝ)^k := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hR2 _
      have hrow0 : 0 ≤ rowTerm T (m+k+1) k := by unfold rowTerm; positivity
      have hrr : rowTerm T (m+k+1) k*(β*R)^(2*k) ≤ (1/2:ℝ)^k+B*(9/10:ℝ)^k := by
        exact (mul_le_mul_of_nonneg_left hbase hrow0).trans
          (by simpa [show m+1+k=m+k+1 by omega] using hrow)
      dsimp [f,g]
      rw [show k+m=m+k by omega]
      exact htail.trans (mul_le_mul_of_nonneg_left hrr (mul_nonneg (by positivity) hX))
  have hs : Summable (fun k => f (k+m)) :=
    Summable.of_nonneg_of_le (fun _ => hf0 _) hfg hgsum.summable
  have hf : Summable f := (summable_nat_add_iff m).1 hs
  have hz : ∑ q ∈ range m, f q=0 := by
    apply sum_eq_zero
    intro q hq
    unfold f
    rw [bump_cell_zero A β R hβ hA hR m q (mem_range.mp hq),zero_mul]
  have hshift := hf.sum_add_tsum_nat_add m
  rw [hz,zero_add] at hshift
  have hsum := hs.tsum_le_tsum hfg hgsum.summable
  rw [hshift,hgsum.tsum_eq] at hsum
  rw [KDist_eq_jetSum A β R hβ _ _ (bump_admissible A β hβ hA m) (base_admissible A β hβ hA)]
  change (∑' q, jetCell R b d q)*gain β R m ≤ _
  rw [←tsum_mul_right]
  exact hsum.trans_eq (by dsimp [T,X]; ring)

def validConstant (A β R C : ℝ) : Prop :=
  ∀ b d : ℕ→ℝ, p878zl_admissible A β p878zk_flat b →
    p878zl_admissible A β p878zk_flat d → ∀ n : ℕ,
    factWeight n*|b (n+1)-d (n+1)| ≤ C*originality02_KDist R b d

theorem physical_factorial_quadratic_lower (A β : ℝ) (hβ : 0 < β) (hA : β < A) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ R C : ℝ,
      1 < β*R → (β*R)^2-1 ≤ δ → 0 ≤ C → validConstant A β R C →
      c/((β*R)^2-1)^2 ≤ C := by
  obtain ⟨N,M,hM,hbound⟩ := bump_norm_upper A β hβ hA.le
  have hA0 : 0 < A := hβ.trans hA
  let T := (A/β)^2
  have hT : 0 < T := by dsimp [T]; positivity
  let c := β^2/(4*Real.exp 1*(M*T*(A+β)))
  let δ := 1/(2*((N:ℝ)+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨c,δ,hc,hδ,?_⟩
  intro R C hR hxδ hC hvalid
  let x := (β*R)^2-1
  have hx : 0 < x := by dsimp [x]; nlinarith
  have hR0 : 0 < R := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos hβ.le h; linarith
  have hx1 : x ≤ 1/2 := by
    apply hxδ.trans
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 2*((N:ℝ)+1))).mpr
    linarith
  have hxN : x*(N:ℝ) ≤ 1/2 := by
    have hh : x*(2*((N:ℝ)+1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < 2*((N:ℝ)+1))).mp hxδ
    nlinarith
  obtain ⟨p,hpN,hp,hgain⟩ := diagonal_quadratic_lower N x hx hx1 hxN
  let m := p-1
  have hm : m+1=p := by dsimp [m]; omega
  have hg : β^2/(4*Real.exp 1*x^2) ≤ gain β R m := by
    have hh := mul_le_mul_of_nonneg_left hgain (sq_nonneg β)
    unfold gain
    have hcast : (m:ℝ)+1=p := by exact_mod_cast hm
    rw [←hcast] at hh
    rw [show (1+x)=(β*R)^2 by dsimp [x]; ring,←pow_mul,←hm] at hh
    convert hh using 1 <;> ring
  let b := bumpChain A β m
  let d := baseChain β
  let W := factWeight m*(A-β)
  have hW : 0 < W := mul_pos (factWeight_pos m) (sub_pos.mpr hA)
  have hv := hvalid b d (bump_admissible A β hβ hA.le m) (base_admissible A β hβ hA.le) m
  have hv' : W ≤ C*originality02_KDist R b d := by
    simpa [W,b,d,bumpChain,baseChain,abs_of_pos (sub_pos.mpr hA)] using hv
  have hD := hbound R hR0 (by dsimp [x] at hx1; linarith) m (by omega)
  have hD' : originality02_KDist R b d*gain β R m ≤ (M*T*(A+β))*W := by
    dsimp [W,T]
    convert hD using 1 <;> dsimp [b,d] <;> ring
  have hchain : W*gain β R m ≤ C*((M*T*(A+β))*W) := calc
    _ ≤ (C*originality02_KDist R b d)*gain β R m :=
      mul_le_mul_of_nonneg_right hv' (gain_pos β R hβ hR0 m).le
    _ = C*(originality02_KDist R b d*gain β R m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD' hC
  have hg' : gain β R m ≤ C*(M*T*(A+β)) := by
    apply (mul_le_mul_right hW).mp
    convert hchain using 1 <;> ring
  have hpos : 0 < M*T*(A+β) := by positivity
  change c/x^2 ≤ C
  apply (div_le_iff₀ (sq_pos_of_pos hx)).mpr
  dsimp [c]
  apply (div_le_iff₀ (by positivity : 0 < 4*Real.exp 1*(M*T*(A+β)))).mpr
  have hh := (div_le_iff₀ (by positivity : 0 < 4*Real.exp 1*x^2)).mp (hg.trans hg')
  convert hh using 1 <;> ring

#print axioms bump_norm_upper
#print axioms physical_factorial_quadratic_lower
end
end Lanzarini.Originality06
