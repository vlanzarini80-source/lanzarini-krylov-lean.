import Mathlib
open scoped Topology
namespace Lanzarini
noncomputable section

theorem p878v_local_pow {M : Type*} [Monoid M] (F : ℝ → M) (R : ℝ)
    (hzero : F 0 = 1)
    (hadd : ∀ x y : ℝ, |x|+|y| < R → F (x+y) = F x * F y)
    (x : ℝ) (n : ℕ) (hn : (n:ℝ)*|x| < R) :
    F ((n:ℝ)*x) = F x ^ n := by
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    have hn' : (n:ℝ)*|x| < R := by
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      linarith [abs_nonneg x]
    have h : |(n:ℝ)*x|+|x| < R := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
      simpa only [Nat.cast_succ,add_mul,one_mul] using hn
    rw [Nat.cast_succ,add_mul,one_mul,hadd _ _ h,ih hn',pow_succ]

theorem p878v_subdivision_consistency {M : Type*} [Monoid M] (F : ℝ → M) (R : ℝ)
    (hzero : F 0 = 1)
    (hadd : ∀ x y : ℝ, |x|+|y| < R → F (x+y) = F x * F y)
    (x : ℝ) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hx : |x/(n:ℝ)| < R) (hy : |x/(m:ℝ)| < R) :
    F (x/(n:ℝ))^n = F (x/(m:ℝ))^m := by
  let y := x/((n:ℝ)*(m:ℝ))
  have hnR : (n:ℝ) ≠ 0 := by positivity
  have hmR : (m:ℝ) ≠ 0 := by positivity
  have ha : (m:ℝ)*y = x/(n:ℝ) := by
    dsimp [y]
    field_simp
  have hb : (n:ℝ)*y = x/(m:ℝ) := by
    dsimp [y]
    field_simp
  have hma : (m:ℝ)*|y| < R := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)),← abs_mul,ha]
    exact hx
  have hnb : (n:ℝ)*|y| < R := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)),← abs_mul,hb]
    exact hy
  rw [← ha,← hb,p878v_local_pow F R hzero hadd y m hma,
    p878v_local_pow F R hzero hadd y n hnb,← pow_mul,← pow_mul,Nat.mul_comm m n]

theorem p878v_exists_subdivision (R : ℝ) (hR : 0 < R) (x : ℝ) :
    ∃ n : ℕ, 0 < n ∧ |x/(n:ℝ)| < R := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|x|/R)
  have hn0 : 0 < (n:ℝ) := (div_nonneg (abs_nonneg x) hR.le).trans_lt hn
  refine ⟨n,by exact_mod_cast hn0,?_⟩
  rw [abs_div,abs_of_pos hn0]
  have h := (div_lt_iff₀ hR).mp hn
  exact (div_lt_iff₀ hn0).2 (by linarith)

theorem p878v_extend_local_monoid {M : Type*} [Monoid M] (F : ℝ → M) (R : ℝ)
    (hR : 0 < R) (hzero : F 0 = 1)
    (hadd : ∀ x y : ℝ, |x|+|y| < R → F (x+y) = F x * F y) :
    ∃ G : ℝ → M, G 0 = 1 ∧ (∀ x y, G (x+y) = G x * G y) ∧
      (∀ x : ℝ, |x| < R → G x = F x) := by
  let n : ℝ → ℕ := fun x => Classical.choose (p878v_exists_subdivision R hR x)
  have hn (x : ℝ) : 0 < n x ∧ |x/(n x:ℝ)| < R :=
    Classical.choose_spec (p878v_exists_subdivision R hR x)
  let G : ℝ → M := fun x => F (x/(n x:ℝ))^(n x)
  have hchoose (x : ℝ) (m : ℕ) (hm : 0 < m) (hx : |x/(m:ℝ)| < R) :
      G x = F (x/(m:ℝ))^m :=
    p878v_subdivision_consistency F R hzero hadd x (n x) m (hn x).1 hm (hn x).2 hx
  have hlocal (x : ℝ) (hx : |x| < R) : G x = F x := by
    simpa using hchoose x 1 (by decide) (by simpa using hx)
  refine ⟨G, (hlocal 0 (by simpa using hR)).trans hzero,?_,hlocal⟩
  intro x y
  obtain ⟨m,hm,hmxy⟩ := p878v_exists_subdivision R hR (|x|+|y|)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsmall : |x/(m:ℝ)|+|y/(m:ℝ)| < R := by
    rw [abs_div,abs_div,abs_of_pos hmR,← add_div]
    simpa only [abs_div,abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y)),
      abs_of_pos hmR] using hmxy
  have hx : |x/(m:ℝ)| < R := by linarith [abs_nonneg (y/(m:ℝ))]
  have hy : |y/(m:ℝ)| < R := by linarith [abs_nonneg (x/(m:ℝ))]
  have hxy : |(x+y)/(m:ℝ)| < R := by
    rw [add_div]
    exact (abs_add_le _ _).trans_lt hsmall
  have hcomm : Commute (F (x/(m:ℝ))) (F (y/(m:ℝ))) := by
    change F (x/(m:ℝ))*F (y/(m:ℝ)) = F (y/(m:ℝ))*F (x/(m:ℝ))
    rw [← hadd _ _ hsmall,← hadd _ _ (by linarith : |y/(m:ℝ)|+|x/(m:ℝ)| < R),add_comm]
  rw [hchoose (x+y) m hm hxy,hchoose x m hm hx,hchoose y m hm hy,
    add_div,hadd _ _ hsmall,hcomm.mul_pow]

#print axioms p878v_local_pow
#print axioms p878v_subdivision_consistency
#print axioms p878v_exists_subdivision
#print axioms p878v_extend_local_monoid
end
end Lanzarini
