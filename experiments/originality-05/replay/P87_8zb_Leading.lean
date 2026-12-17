import P87_8zb_Phase
import P87_8zb_Q
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

theorem p878zb_cut (A B : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → A i j = 0)
    (hB : ∀ i j, i.val > j.val+1 ∨ j.val > i.val+1 → B i j = 0)
    (hsa : A.conjTranspose=A) (hsb : B.conjTranspose=B)
    (m : ℕ) (hAB : ∀ i j, i ≠ j ∨ i.val < m → A i j = B i j)
    (z d : Fin N) (hz : z.val=0) (hd : d.val=m) (k : ℕ) (hk : k ≤ 2*m) :
    (∑ i : Fin N, ∑ j : Fin N, (((i.val:ℂ)+j.val)/2 * p878zb_phase k (2*m-k)) *
      (p878zb_T A z i j k (2*m-k) - p878zb_T B z i j k (2*m-k))) =
    p878zb_w m k * (star ((B^m) d z)*(A d d - B d d)*((B^m) d z)) := by
  rw [←p878zb_central A B hA hB hsa hsb m hAB z d hz hd]
  have ht (D : Matrix (Fin N) (Fin N) ℂ) (hs : D.conjTranspose=D) :
      (D^(2*m+1)) z z = ∑ i, ∑ j, p878zb_T D z i j k (2*m-k) := by
    rw [p878zb_total D hs,Nat.add_sub_of_le hk]
  rw [ht A hsa,ht B hsb]
  simp only [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hn : p878zb_T A z i j k (2*m-k) = p878zb_T B z i j k (2*m-k)
  · simp [hn]
  have hv := p878zb_support A B hA hB m hAB z i j hz k (2*m-k) (by omega) hn
  rw [←Nat.cast_add,hv]
  rfl

theorem p878zb_delta (a c b : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (ha : ∀ i : Fin N, i.val < m → a i=c i)
    (z d : Fin N) (hz : z.val=0) (hd : d.val=m) :
    p878za_scalarTaylorCoefficient N a b z (2*m) -
      p878za_scalarTaylorCoefficient N c b z (2*m) =
    -((1/(2*(2*(m:ℂ)-1)*(m.factorial:ℂ)^2)) *
      (star ((jacobiComplex N c b ^ m) d z)*
      (jacobiComplex N a b d d - jacobiComplex N c b d d)*
      ((jacobiComplex N c b ^ m) d z))).re := by
  unfold p878za_scalarTaylorCoefficient
  rw [show ∀ x y : ℝ, -x - -y = -(x-y) by intros; ring,←Complex.sub_re,←p878zb_sum_weights m hm,Finset.sum_mul]
  apply congrArg Neg.neg
  apply congrArg Complex.re
  simp only [←Finset.sum_sub_distrib,←mul_sub]
  apply Finset.sum_congr rfl
  intro k hk
  exact p878zb_cut _ _ (p878za_jacobiComplex_band N a b)
    (p878za_jacobiComplex_band N c b) (jacobiComplex_conjTranspose N a b)
    (jacobiComplex_conjTranspose N c b) m (p878za_jacobiComplex_tail_congr N a c b m ha)
    z d hz hd k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
#print axioms p878zb_cut
#print axioms p878zb_delta
end
end Lanzarini
