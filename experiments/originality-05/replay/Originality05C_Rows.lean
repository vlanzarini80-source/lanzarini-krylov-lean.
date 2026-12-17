import Originality05C_Bounds
import Originality05C_Factorial
namespace Lanzarini.Originality05C
open Finset Filter
open scoped Topology
noncomputable section

def rowTerm (T : ℝ) (p k : ℕ) : ℝ :=
  ((k:ℝ)+1)*(2*k+1)*((2*p).choose k:ℝ)*T^k *
    (((p-k-1).factorial:ℝ)/((p-1).factorial:ℝ))^2

theorem rowTerm_near (T : ℝ) (hT : 0 ≤ T) (p k : ℕ) (hp : 0 < p)
    (hk : k < p) (hnear : 2*k ≤ p) :
    rowTerm T p k ≤ (48*T/(p:ℝ))^k :=
  near_geometric p k T _ hp hT (by positivity)
    (factorial_ratio_prefix p k k hp hk le_rfl hnear)

theorem rowTerm_far (T : ℝ) (hT : 1 ≤ T) (p k : ℕ) (hp : 2 ≤ p)
    (hpT : 16*T ≤ (p:ℝ)) (hk : k < p) (hfar : p < 2*k) :
    rowTerm T p k ≤ 48*T*(p:ℝ)^2*(1/2:ℝ)^p := by
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hc : ((2*p).choose k:ℝ) ≤ (4:ℝ)^p := by
    calc
      _ ≤ (2:ℝ)^(2*p) := by exact_mod_cast Nat.choose_le_two_pow (2*p) k
      _ = _ := by rw [pow_mul]; norm_num
  have hK : (k:ℝ)+1 ≤ p := by exact_mod_cast (show k+1 ≤ p by omega)
  have hK0 : 0 ≤ (k:ℝ) := by positivity
  have hpref : ((k:ℝ)+1)*(2*k+1) ≤ 6*(p:ℝ)^2 := by nlinarith
  have hpow : T^k ≤ T^p := pow_le_pow_right₀ hT hk.le
  have hr := factorial_ratio_prefix p k (p/2) (by omega) hk (by omega) (by omega)
  have ha : 0 ≤ 2/(p:ℝ) := by positivity
  have ha1 : 2/(p:ℝ) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr (by linarith)
  have he : (2/(p:ℝ))^(2*(p/2)) ≤ (2/(p:ℝ))^(p-1) := by
    by_cases h : 2*(p/2)=p-1
    · rw [h]
    · rw [show 2*(p/2)=p-1+1 by omega, pow_succ]
      exact mul_le_of_le_one_right (by positivity) ha1
  have hr' := hr.trans he
  calc
    _ ≤ 6*(p:ℝ)^2 * 4^p * T^p * (2/(p:ℝ))^(p-1) := by
      unfold rowTerm
      gcongr
    _ = 24*T*(p:ℝ)^2*(8*T/(p:ℝ))^(p-1) := by
      have h4 : (4:ℝ)^p = 4^(p-1)*4 := by
        conv_lhs => rw [show p=p-1+1 by omega, pow_succ]
      have hTp : T^p = T^(p-1)*T := by
        conv_lhs => rw [show p=p-1+1 by omega, pow_succ]
      rw [h4,hTp]
      calc
        _ = 24*T*(p:ℝ)^2*(4^(p-1)*T^(p-1)*(2/(p:ℝ))^(p-1)) := by ring
        _ = _ := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
    _ ≤ 24*T*(p:ℝ)^2*(1/2:ℝ)^(p-1) := by
      have hh : 8*T/(p:ℝ) ≤ (1/2:ℝ) :=
        (div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr (by linarith)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
    _ = _ := by
      have hh : (1/2:ℝ)^p = (1/2:ℝ)^(p-1)*(1/2:ℝ) := by
        conv_lhs => rw [show p=p-1+1 by omega, pow_succ]
      rw [hh]
      ring

#print axioms rowTerm_near
#print axioms rowTerm_far

theorem row_contraction (T : ℝ) (hT : 1 ≤ T) :
    ∃ N : ℕ, ∀ p ≥ N,
      (∑ i ∈ range (p-1), rowTerm T p (i+1)) ≤ 1/2 := by
  obtain ⟨N0,hN0⟩ := exists_nat_ge (192*T+2)
  have htend : Tendsto (fun p : ℕ => 48*T*((p:ℝ)^3*(1/2:ℝ)^p)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul (48*T)
  obtain ⟨N1,hN1⟩ := eventually_atTop.mp (htend.eventually_le_const (by norm_num : (0:ℝ) < 1/6))
  refine ⟨max N0 N1, ?_⟩
  intro p hp
  have hp0 : N0 ≤ p := le_trans (le_max_left _ _) hp
  have hp1 : N1 ≤ p := le_trans (le_max_right _ _) hp
  have hpR : 192*T+2 ≤ (p:ℝ) := hN0.trans (by exact_mod_cast hp0)
  have hp2 : 2 ≤ p := by
    by_contra! h
    have hh : (p:ℝ) < 2 := by exact_mod_cast h
    linarith
  let r : ℝ := 48*T/(p:ℝ)
  let F : ℝ := 48*T*(p:ℝ)^2*(1/2:ℝ)^p
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1/4 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr
    linarith
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hgeom : (∑ i ∈ range (p-1), r^(i+1)) ≤ 1/3 := by
    simp_rw [pow_succ]
    rw [← sum_mul, geom_sum_eq (by linarith : r ≠ 1)]
    have he : (r^(p-1)-1)/(r-1) = (1-r^(p-1))/(1-r) := by
      field_simp [show r-1 ≠ 0 by linarith, show 1-r ≠ 0 by linarith]
      <;> ring
    rw [he]
    have hden : 0 < 1-r := by linarith
    have hsum : (1-r^(p-1))/(1-r) ≤ 4/3 := by
      apply (div_le_iff₀ hden).mpr
      linarith [pow_nonneg hr0 (p-1)]
    calc
      _ ≤ (4/3:ℝ)*r := mul_le_mul_of_nonneg_right hsum hr0
      _ ≤ _ := by linarith
  have hfar : (p:ℝ)*F ≤ 1/6 := by
    have h := hN1 p hp1
    dsimp [F]
    convert h using 1 <;> ring
  calc
    _ ≤ ∑ i ∈ range (p-1), (r^(i+1)+F) := by
      apply sum_le_sum
      intro i hi
      have hk : i+1 < p := by have := mem_range.mp hi; omega
      by_cases hn : 2*(i+1) ≤ p
      · exact (rowTerm_near T (by linarith) p (i+1) (by omega) hk hn).trans
          (le_add_of_nonneg_right hF)
      · exact (rowTerm_far T hT p (i+1) hp2 (by linarith) hk (by omega)).trans
          (le_add_of_nonneg_left (pow_nonneg hr0 _))
    _ = (∑ i ∈ range (p-1), r^(i+1)) + ((p-1:ℕ):ℝ)*F := by
      rw [sum_add_distrib]
      simp
    _ ≤ (1/3:ℝ)+(p:ℝ)*F := by
      apply add_le_add hgeom
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) hF
    _ ≤ _ := by linarith

#print axioms row_contraction

end
end Lanzarini.Originality05C
