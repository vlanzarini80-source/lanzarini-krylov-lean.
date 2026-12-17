import P87_8zg_Bounds
open scoped BigOperators
namespace Lanzarini
noncomputable section

def p878zg_LK (N : ℕ) (A : ℝ) (r : ℕ) : ℝ :=
  (r+1:ℕ)*((N:ℝ)^2)*(r:ℝ)*((N:ℝ)*A)^r

def p878zg_LQ (N : ℕ) (A : ℝ) (r : ℕ) : ℝ :=
  ((r+1:ℕ):ℝ)^2*(N:ℝ)^3*A*((N:ℝ)*A)^r

theorem p878zg_pair_error {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℂ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hH : ∀ i j, ‖H i j‖ ≤ A) (hG : ∀ i j, ‖G i j‖ ≤ A)
    (hHG : ∀ i j, ‖H i j-G i j‖ ≤ δ)
    (k l : ℕ) (i j z : Fin N) :
    ‖star ((H^k) i z)*((H^l) j z)-star ((G^k) i z)*((G^l) j z)‖ ≤
      ((k+l:ℕ):ℝ)*δ*((N:ℝ)*A)^(k+l) := by
  let T := (N:ℝ)*A
  have h := p878zg_mul_sub_bound (star ((H^k) i z)) ((H^l) j z)
    (star ((G^k) i z)) ((G^l) j z) (T^k) (T^l)
    ((k:ℝ)*δ*T^k) ((l:ℝ)*δ*T^l)
    (by simpa [T] using p878zg_matrix_power_bound H A hA hH k i z)
    (p878zg_matrix_power_bound G A hA hG l j z)
    (by simpa only [←star_sub,norm_star,T] using p878zg_matrix_power_error H G A δ hA hδ hH hG hHG k i z)
    (p878zg_matrix_power_error H G A δ hA hδ hH hG hHG l j z)
  refine h.trans_eq ?_
  push_cast
  rw [pow_add]
  ring

theorem p878zg_triple_error {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℂ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hH : ∀ i j, ‖H i j‖ ≤ A) (hG : ∀ i j, ‖G i j‖ ≤ A)
    (hHG : ∀ i j, ‖H i j-G i j‖ ≤ δ)
    (k l : ℕ) (i j z : Fin N) :
    ‖star ((H^k) i z)*H i j*((H^l) j z)-star ((G^k) i z)*G i j*((G^l) j z)‖ ≤
      ((k+l+1:ℕ):ℝ)*δ*A*((N:ℝ)*A)^(k+l) := by
  let T := (N:ℝ)*A
  have hB (X : Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i j, ‖X i j‖ ≤ A) :
      ‖star ((X^k) i z)*((X^l) j z)‖ ≤ T^(k+l) := by
    rw [norm_mul,norm_star,pow_add]
    exact mul_le_mul (p878zg_matrix_power_bound X A hA hX k i z)
      (p878zg_matrix_power_bound X A hA hX l j z) (norm_nonneg _) (by positivity)
  have he := p878zg_mul_sub_bound (star ((H^k) i z)*((H^l) j z)) (H i j)
    (star ((G^k) i z)*((G^l) j z)) (G i j) (T^(k+l)) A
    (((k+l:ℕ):ℝ)*δ*T^(k+l)) (δ*A)
    (hB H hH) (hG i j) (p878zg_pair_error H G A δ hA hδ hH hG hHG k l i j z)
    ((hHG i j).trans (by nlinarith))
  rw [show star ((H^k) i z)*H i j*((H^l) j z)=
    (star ((H^k) i z)*((H^l) j z))*H i j by ring,
    show star ((G^k) i z)*G i j*((G^l) j z)=
    (star ((G^k) i z)*((G^l) j z))*G i j by ring]
  refine he.trans_eq ?_
  push_cast
  ring

theorem p878zg_K_lipschitz {N : ℕ} (a c b d : Fin N → ℝ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hae : ∀ i, |a i-c i| ≤ δ) (hbe : ∀ i, |b i-d i| ≤ δ)
    (z : Fin N) (r : ℕ) :
    |p878zd_Kcoeff N a b z r-p878zd_Kcoeff N c d z r| ≤ p878zg_LK N A r*δ := by
  let H := jacobiComplex N a b
  let G := jacobiComplex N c d
  let T := (N:ℝ)*A
  have hH := p878zg_jacobi_bound a b A (by linarith) ha hb
  have hG := p878zg_jacobi_bound c d A (by linarith) hc hd
  have hHG := p878zg_jacobi_error a c b d δ hδ hae hbe
  unfold p878zd_Kcoeff
  rw [←Complex.sub_re,←Finset.sum_sub_distrib]
  simp only [←Finset.sum_sub_distrib,←mul_sub,p878zd_U]
  apply (Complex.abs_re_le_norm _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖∑ i : Fin N, (i.val:ℂ)*p878zb_phase k (r-k)*
       (star ((H^k) i z)*((H^(r-k)) i z)-star ((G^k) i z)*((G^(r-k)) i z))‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range (r+1), ∑ _ : Fin N, (N:ℝ)*(r:ℝ)*δ*T^r := by
      apply Finset.sum_le_sum
      intro k hk
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hp := p878zg_pair_error H G A δ hA hδ hH hG hHG k (r-k) i i z
      rw [Nat.add_sub_of_le hkr] at hp
      rw [norm_mul,norm_mul]
      have hi : ‖(i.val:ℂ)‖ ≤ (N:ℝ) := by
        simp
      calc
        _ ≤ (N:ℝ)*1*((r:ℝ)*δ*T^r) := by gcongr; exact p878zg_phase_bound k (r-k)
        _ = _ := by ring
    _ = _ := by simp [p878zg_LK,T]; ring

theorem p878zg_Q_lipschitz {N : ℕ} (a c b d : Fin N → ℝ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hae : ∀ i, |a i-c i| ≤ δ) (hbe : ∀ i, |b i-d i| ≤ δ)
    (z : Fin N) (r : ℕ) :
    |p878za_scalarTaylorCoefficient N a b z r-p878za_scalarTaylorCoefficient N c d z r| ≤
      p878zg_LQ N A r*δ := by
  let H := jacobiComplex N a b
  let G := jacobiComplex N c d
  let T := (N:ℝ)*A
  have hH := p878zg_jacobi_bound a b A (by linarith) ha hb
  have hG := p878zg_jacobi_bound c d A (by linarith) hc hd
  have hHG := p878zg_jacobi_error a c b d δ hδ hae hbe
  unfold p878za_scalarTaylorCoefficient
  rw [neg_sub_neg,abs_sub_comm,←Complex.sub_re,←Finset.sum_sub_distrib]
  simp only [←Finset.sum_sub_distrib,←mul_sub]
  apply (Complex.abs_re_le_norm _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖∑ i : Fin N, ∑ j : Fin N,
      (((i.val:ℂ)+(j.val:ℂ))/2*p878zb_phase k (r-k))*
      (star ((H^k) i z)*H i j*((H^(r-k)) j z)-
       star ((G^k) i z)*G i j*((G^(r-k)) j z))‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range (r+1), ∑ _ : Fin N, ∑ _ : Fin N,
      (N:ℝ)*((r+1:ℕ):ℝ)*δ*A*T^r := by
      apply Finset.sum_le_sum
      intro k hk
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hp := p878zg_triple_error H G A δ hA hδ hH hG hHG k (r-k) i j z
      rw [Nat.add_sub_of_le hkr] at hp
      rw [norm_mul,norm_mul]
      have hi : ‖(i.val:ℂ)‖ ≤ (N:ℝ) := by simp
      have hj : ‖(j.val:ℂ)‖ ≤ (N:ℝ) := by simp
      have hw : ‖((i.val:ℂ)+(j.val:ℂ))/2‖ ≤ (N:ℝ) := by
        rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
        apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        linarith [norm_add_le (i.val:ℂ) (j.val:ℂ)]
      calc
        _ ≤ (N:ℝ)*1*(((r+1:ℕ):ℝ)*δ*A*T^r) := by gcongr; exact p878zg_phase_bound k (r-k)
        _ = _ := by ring
    _ = _ := by simp [p878zg_LQ,T]; ring

#print axioms p878zg_pair_error
#print axioms p878zg_triple_error
#print axioms p878zg_K_lipschitz
#print axioms p878zg_Q_lipschitz
end
end Lanzarini
