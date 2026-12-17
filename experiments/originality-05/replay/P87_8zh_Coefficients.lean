import P87_8zh_Sparse
import P87_8zg_Coefficients
open scoped BigOperators
namespace Lanzarini
noncomputable section

def p878zh_SK (A : ℝ) (r : ℕ) : ℝ :=
  (r+1:ℕ)*(r:ℝ)^2*(3*A)^r

def p878zh_SQ (A : ℝ) (r : ℕ) : ℝ :=
  ((r+1:ℕ):ℝ)^2*(r:ℝ)*A*(3*A)^r

-- Use the better of the two independently proved bounds at each order.
def p878zh_LK (N : ℕ) (A : ℝ) (r : ℕ) : ℝ := min (p878zg_LK N A r) (p878zh_SK A r)
def p878zh_LQ (N : ℕ) (A : ℝ) (r : ℕ) : ℝ := min (p878zg_LQ N A r) (p878zh_SQ A r)

theorem p878zh_point_power {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hband : p878zd_Banded H) (A : ℝ) (hA : 1 ≤ A)
    (hH : ∀ i j, ‖H i j‖ ≤ A) (k : ℕ) (i z : Fin N) :
    ‖(H^k) i z‖ ≤ (3*A)^k :=
  (Finset.single_le_sum (fun j _ => norm_nonneg ((H^k) j z)) (Finset.mem_univ i)).trans
    (p878zh_column_power H hband A hA hH k z)

theorem p878zh_K_sum_error {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℂ)
    (hHb : p878zd_Banded H) (hGb : p878zd_Banded G)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hH : ∀ i j, ‖H i j‖ ≤ A) (hG : ∀ i j, ‖G i j‖ ≤ A)
    (hHG : ∀ i j, ‖H i j-G i j‖ ≤ δ)
    (z : Fin N) (k l : ℕ) :
    ∑ i, ‖star ((H^k) i z)*((H^l) i z)-star ((G^k) i z)*((G^l) i z)‖ ≤
      ((k+l:ℕ):ℝ)*δ*(3*A)^(k+l) := by
  let T := 3*A
  calc
    _ ≤ ∑ i, (T^k*‖(H^l) i z-(G^l) i z‖+‖(H^k) i z-(G^k) i z‖*T^l) := by
      apply Finset.sum_le_sum
      intro i _
      apply p878zg_mul_sub_bound
      · simpa only [norm_star] using p878zh_point_power H hHb A hA hH k i z
      · exact p878zh_point_power G hGb A hA hG l i z
      · rw [←star_sub,norm_star]
      · rfl
    _ = T^k*(∑ i, ‖(H^l) i z-(G^l) i z‖)+(∑ i, ‖(H^k) i z-(G^k) i z‖)*T^l := by
      simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    _ ≤ T^k*((l:ℝ)*δ*T^l)+((k:ℝ)*δ*T^k)*T^l := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (p878zh_column_error H G hHb hGb A δ hA hδ hH hG hHG l z) (by positivity))
        (mul_le_mul_of_nonneg_right (p878zh_column_error H G hHb hGb A δ hA hδ hH hG hHG k z) (by positivity))
    _ = _ := by push_cast; rw [pow_add]; ring

-- The two index sums factor, so no N^2 loss appears for the central matrix.
theorem p878zh_Q_sum_error {N : ℕ} (H G : Matrix (Fin N) (Fin N) ℂ)
    (hHb : p878zd_Banded H) (hGb : p878zd_Banded G)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (hH : ∀ i j, ‖H i j‖ ≤ A) (hG : ∀ i j, ‖G i j‖ ≤ A)
    (hHG : ∀ i j, ‖H i j-G i j‖ ≤ δ)
    (z : Fin N) (k l : ℕ) :
    ∑ i, ∑ j, ‖star ((H^k) i z)*H i j*((H^l) j z)-star ((G^k) i z)*G i j*((G^l) j z)‖ ≤
      ((k+l+1:ℕ):ℝ)*δ*A*(3*A)^(k+l) := by
  let T := 3*A
  let x (i : Fin N) := ‖(H^k) i z‖
  let y (j : Fin N) := ‖(H^l) j z‖
  let v (i : Fin N) := ‖(G^k) i z‖
  let w (j : Fin N) := ‖(G^l) j z‖
  let e (i : Fin N) := ‖(H^k) i z-(G^k) i z‖
  let f (j : Fin N) := ‖(H^l) j z-(G^l) j z‖
  have hx : ∑ i, x i ≤ T^k := p878zh_column_power H hHb A hA hH k z
  have hw : ∑ j, w j ≤ T^l := p878zh_column_power G hGb A hA hG l z
  have hy : ∑ j, y j ≤ T^l := p878zh_column_power H hHb A hA hH l z
  have he : ∑ i, e i ≤ (k:ℝ)*δ*T^k := p878zh_column_error H G hHb hGb A δ hA hδ hH hG hHG k z
  have hf : ∑ j, f j ≤ (l:ℝ)*δ*T^l := p878zh_column_error H G hHb hGb A δ hA hδ hH hG hHG l z
  calc
    _ ≤ ∑ i, ∑ j, (x i*A*f j+x i*(δ*A)*w j+e i*A*w j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [show star ((H^k) i z)*H i j*((H^l) j z)-star ((G^k) i z)*G i j*((G^l) j z) =
        star ((H^k) i z)*H i j*((H^l) j z-(G^l) j z)+
        star ((H^k) i z)*(H i j-G i j)*((G^l) j z)+
        star ((H^k) i z-(G^k) i z)*G i j*((G^l) j z) by simp only [star_sub]; ring]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · apply (norm_add_le _ _).trans
        simp only [norm_mul,norm_star]
        apply add_le_add
        · dsimp [x,f]; gcongr; exact hH i j
        · dsimp [x,w]; gcongr; exact (hHG i j).trans (by nlinarith)
      · simp only [norm_mul,norm_star]
        dsimp [e,w]; gcongr; exact hG i j
    _ = (∑ i, x i)*A*(∑ j, f j)+(∑ i, x i)*(δ*A)*(∑ j, w j)+(∑ i, e i)*A*(∑ j, w j) := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_mul]
    _ ≤ T^k*A*((l:ℝ)*δ*T^l)+T^k*(δ*A)*T^l+((k:ℝ)*δ*T^k)*A*T^l := by
      have hxn : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hwn : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hen : 0 ≤ ∑ i, e i := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have hfn : 0 ≤ ∑ i, f i := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      gcongr
    _ = _ := by push_cast; rw [pow_add]; ring

theorem p878zh_K_sparse_lipschitz {N : ℕ} (a c b d : Fin N → ℝ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hae : ∀ i, |a i-c i| ≤ δ) (hbe : ∀ i, |b i-d i| ≤ δ)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878zd_Kcoeff N a b z r-p878zd_Kcoeff N c d z r| ≤ p878zh_SK A r*δ := by
  let H := jacobiComplex N a b
  let G := jacobiComplex N c d
  have hHb := p878za_jacobiComplex_band N a b
  have hGb := p878za_jacobiComplex_band N c d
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
    _ ≤ ∑ _ ∈ Finset.range (r+1), (r:ℝ)*((r:ℝ)*δ*(3*A)^r) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i, (r:ℝ)*‖star ((H^k) i z)*((H^(r-k)) i z)-star ((G^k) i z)*((G^(r-k)) i z)‖ := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i.val ≤ r
          · rw [norm_mul,norm_mul]
            have hwi : ‖(i.val:ℂ)‖ ≤ (r:ℝ) := by simp; exact_mod_cast hi
            calc
              _ ≤ (r:ℝ)*1*‖star ((H^k) i z)*((H^(r-k)) i z)-star ((G^k) i z)*((G^(r-k)) i z)‖ := by
                gcongr; exact p878zg_phase_bound k (r-k)
              _ = _ := by ring
          · have hv : k < i.val := by omega
            rw [p878zb_band H hHb z i hz k hv,p878zb_band G hGb z i hz k hv]
            simp
        _ = (r:ℝ)*(∑ i, ‖star ((H^k) i z)*((H^(r-k)) i z)-star ((G^k) i z)*((G^(r-k)) i z)‖) := by rw [Finset.mul_sum]
        _ ≤ _ := by
          have hp := p878zh_K_sum_error H G hHb hGb A δ hA hδ hH hG hHG z k (r-k)
          rw [Nat.add_sub_of_le hkr] at hp
          exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by simp [p878zh_SK]; ring

theorem p878zh_Q_sparse_lipschitz {N : ℕ} (a c b d : Fin N → ℝ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hae : ∀ i, |a i-c i| ≤ δ) (hbe : ∀ i, |b i-d i| ≤ δ)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878za_scalarTaylorCoefficient N a b z r-p878za_scalarTaylorCoefficient N c d z r| ≤ p878zh_SQ A r*δ := by
  let H := jacobiComplex N a b
  let G := jacobiComplex N c d
  have hHb := p878za_jacobiComplex_band N a b
  have hGb := p878za_jacobiComplex_band N c d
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
    _ ≤ ∑ _ ∈ Finset.range (r+1), (r:ℝ)*(((r+1:ℕ):ℝ)*δ*A*(3*A)^r) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i, ∑ j, (r:ℝ)*‖star ((H^k) i z)*H i j*((H^(r-k)) j z)-
          star ((G^k) i z)*G i j*((G^(r-k)) j z)‖ := by
          apply Finset.sum_le_sum
          intro i _
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro j _
          by_cases hi : i.val ≤ r
          · by_cases hj : j.val ≤ r
            · rw [norm_mul,norm_mul]
              have hwi : ‖(i.val:ℂ)‖ ≤ (r:ℝ) := by simp; exact_mod_cast hi
              have hwj : ‖(j.val:ℂ)‖ ≤ (r:ℝ) := by simp; exact_mod_cast hj
              have hw : ‖((i.val:ℂ)+(j.val:ℂ))/2‖ ≤ (r:ℝ) := by
                rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
                apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
                linarith [norm_add_le (i.val:ℂ) (j.val:ℂ)]
              calc
                _ ≤ (r:ℝ)*1*‖star ((H^k) i z)*H i j*((H^(r-k)) j z)-
                  star ((G^k) i z)*G i j*((G^(r-k)) j z)‖ := by gcongr; exact p878zg_phase_bound k (r-k)
                _ = _ := by ring
            · have hv : r-k < j.val := by omega
              rw [p878zb_band H hHb z j hz (r-k) hv,p878zb_band G hGb z j hz (r-k) hv]
              simp
          · have hv : k < i.val := by omega
            rw [p878zb_band H hHb z i hz k hv,p878zb_band G hGb z i hz k hv]
            simp
        _ = (r:ℝ)*(∑ i, ∑ j, ‖star ((H^k) i z)*H i j*((H^(r-k)) j z)-
          star ((G^k) i z)*G i j*((G^(r-k)) j z)‖) := by simp [Finset.mul_sum]
        _ ≤ _ := by
          have hp := p878zh_Q_sum_error H G hHb hGb A δ hA hδ hH hG hHG z k (r-k)
          rw [Nat.add_sub_of_le hkr] at hp
          exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by simp [p878zh_SQ]; ring

theorem p878zh_K_lipschitz {N : ℕ} (a c b d : Fin N → ℝ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hae : ∀ i, |a i-c i| ≤ δ) (hbe : ∀ i, |b i-d i| ≤ δ)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878zd_Kcoeff N a b z r-p878zd_Kcoeff N c d z r| ≤ p878zh_LK N A r*δ := by
  unfold p878zh_LK
  rcases le_total (p878zg_LK N A r) (p878zh_SK A r) with h|h
  · rw [min_eq_left h]; exact p878zg_K_lipschitz a c b d A δ hA hδ ha hc hb hd hae hbe z r
  · rw [min_eq_right h]; exact p878zh_K_sparse_lipschitz a c b d A δ hA hδ ha hc hb hd hae hbe z hz r

theorem p878zh_Q_lipschitz {N : ℕ} (a c b d : Fin N → ℝ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hae : ∀ i, |a i-c i| ≤ δ) (hbe : ∀ i, |b i-d i| ≤ δ)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878za_scalarTaylorCoefficient N a b z r-p878za_scalarTaylorCoefficient N c d z r| ≤ p878zh_LQ N A r*δ := by
  unfold p878zh_LQ
  rcases le_total (p878zg_LQ N A r) (p878zh_SQ A r) with h|h
  · rw [min_eq_left h]; exact p878zg_Q_lipschitz a c b d A δ hA hδ ha hc hb hd hae hbe z r
  · rw [min_eq_right h]; exact p878zh_Q_sparse_lipschitz a c b d A δ hA hδ ha hc hb hd hae hbe z hz r

#print axioms p878zh_point_power
#print axioms p878zh_K_sum_error
#print axioms p878zh_Q_sum_error
#print axioms p878zh_K_sparse_lipschitz
#print axioms p878zh_Q_sparse_lipschitz
#print axioms p878zh_K_lipschitz
#print axioms p878zh_Q_lipschitz
end
end Lanzarini
