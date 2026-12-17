import P87_8zh_Coefficients
import P87_8zh_Comparison
open scoped BigOperators
namespace Lanzarini
noncomputable section

theorem p878zi_phase_norm (k l : ℕ) :
    ‖p878zb_phase k l‖ = 1/((k.factorial:ℝ)*(l.factorial:ℝ)) := by
  simp [p878zb_phase,norm_mul,norm_div,norm_pow,div_mul_div_comm]

theorem p878zi_phase_choose (r k : ℕ) (hk : k ≤ r) :
    ‖p878zb_phase k (r-k)‖ = (r.choose k:ℝ)/(r.factorial:ℝ) := by
  rw [p878zi_phase_norm]
  have h : (r.choose k:ℝ)*(k.factorial:ℝ)*((r-k).factorial:ℝ) = (r.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp
  nlinarith only [h]

theorem p878zi_phase_sum (r : ℕ) :
    ∑ k ∈ Finset.range (r+1), ‖p878zb_phase k (r-k)‖ = (2:ℝ)^r/(r.factorial:ℝ) := by
  calc
    _ = ∑ k ∈ Finset.range (r+1), (r.choose k:ℝ)/(r.factorial:ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact p878zi_phase_choose r k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by
      rw [←Finset.sum_div,←Nat.cast_sum,Nat.sum_range_choose]
      norm_cast

def p878zi_FK (A : ℝ) (r : ℕ) : ℝ :=
  (2:ℝ)^r/(r.factorial:ℝ)*(r:ℝ)^2*(3*A)^r

def p878zi_FQ (A : ℝ) (r : ℕ) : ℝ :=
  (2:ℝ)^r/(r.factorial:ℝ)*(r:ℝ)*((r+1:ℕ):ℝ)*A*(3*A)^r

def p878zi_LK (N : ℕ) (A : ℝ) (r : ℕ) : ℝ := min (p878zh_LK N A r) (p878zi_FK A r)
def p878zi_LQ (N : ℕ) (A : ℝ) (r : ℕ) : ℝ := min (p878zh_LQ N A r) (p878zi_FQ A r)

theorem p878zi_K_factorial_lipschitz {N : ℕ} (a c b d : Fin N → ℝ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hae : ∀ i, |a i-c i| ≤ δ) (hbe : ∀ i, |b i-d i| ≤ δ)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878zd_Kcoeff N a b z r-p878zd_Kcoeff N c d z r| ≤ p878zi_FK A r*δ := by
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
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖p878zb_phase k (r-k)‖*((r:ℝ)*((r:ℝ)*δ*(3*A)^r)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i, ((r:ℝ)*‖p878zb_phase k (r-k)‖)*‖star ((H^k) i z)*((H^(r-k)) i z)-star ((G^k) i z)*((G^(r-k)) i z)‖ := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i.val ≤ r
          · rw [norm_mul,norm_mul]
            have hwi : ‖(i.val:ℂ)‖ ≤ (r:ℝ) := by simp; exact_mod_cast hi
            calc
              _ ≤ ((r:ℝ)*‖p878zb_phase k (r-k)‖)*‖star ((H^k) i z)*((H^(r-k)) i z)-star ((G^k) i z)*((G^(r-k)) i z)‖ := by
                gcongr
              _ = _ := by ring
          · have hv : k < i.val := by omega
            rw [p878zb_band H hHb z i hz k hv,p878zb_band G hGb z i hz k hv]
            simp
        _ = ((r:ℝ)*‖p878zb_phase k (r-k)‖)*(∑ i, ‖star ((H^k) i z)*((H^(r-k)) i z)-star ((G^k) i z)*((G^(r-k)) i z)‖) := by rw [Finset.mul_sum]
        _ ≤ _ := by
          have hp := p878zh_K_sum_error H G hHb hGb A δ hA hδ hH hG hHG z k (r-k)
          rw [Nat.add_sub_of_le hkr] at hp
          calc
            _ ≤ ((r:ℝ)*‖p878zb_phase k (r-k)‖)*_ := mul_le_mul_of_nonneg_left hp (by positivity)
            _ = _ := by ring
    _ = _ := by rw [←Finset.sum_mul,p878zi_phase_sum]; unfold p878zi_FK; ring

theorem p878zi_Q_factorial_lipschitz {N : ℕ} (a c b d : Fin N → ℝ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hae : ∀ i, |a i-c i| ≤ δ) (hbe : ∀ i, |b i-d i| ≤ δ)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878za_scalarTaylorCoefficient N a b z r-p878za_scalarTaylorCoefficient N c d z r| ≤ p878zi_FQ A r*δ := by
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
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖p878zb_phase k (r-k)‖*((r:ℝ)*(((r+1:ℕ):ℝ)*δ*A*(3*A)^r)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i, ∑ j, ((r:ℝ)*‖p878zb_phase k (r-k)‖)*‖star ((H^k) i z)*H i j*((H^(r-k)) j z)-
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
                _ ≤ ((r:ℝ)*‖p878zb_phase k (r-k)‖)*‖star ((H^k) i z)*H i j*((H^(r-k)) j z)-
                  star ((G^k) i z)*G i j*((G^(r-k)) j z)‖ := by gcongr
                _ = _ := by ring
            · have hv : r-k < j.val := by omega
              rw [p878zb_band H hHb z j hz (r-k) hv,p878zb_band G hGb z j hz (r-k) hv]
              simp
          · have hv : k < i.val := by omega
            rw [p878zb_band H hHb z i hz k hv,p878zb_band G hGb z i hz k hv]
            simp
        _ = ((r:ℝ)*‖p878zb_phase k (r-k)‖)*(∑ i, ∑ j, ‖star ((H^k) i z)*H i j*((H^(r-k)) j z)-
          star ((G^k) i z)*G i j*((G^(r-k)) j z)‖) := by simp [Finset.mul_sum]
        _ ≤ _ := by
          have hp := p878zh_Q_sum_error H G hHb hGb A δ hA hδ hH hG hHG z k (r-k)
          rw [Nat.add_sub_of_le hkr] at hp
          calc
            _ ≤ ((r:ℝ)*‖p878zb_phase k (r-k)‖)*_ := mul_le_mul_of_nonneg_left hp (by positivity)
            _ = _ := by ring
    _ = _ := by rw [←Finset.sum_mul,p878zi_phase_sum]; unfold p878zi_FQ; ring

theorem p878zi_K_lipschitz {N : ℕ} (a c b d : Fin N → ℝ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hae : ∀ i, |a i-c i| ≤ δ) (hbe : ∀ i, |b i-d i| ≤ δ)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878zd_Kcoeff N a b z r-p878zd_Kcoeff N c d z r| ≤ p878zi_LK N A r*δ := by
  unfold p878zi_LK
  rcases le_total (p878zh_LK N A r) (p878zi_FK A r) with h|h
  · rw [min_eq_left h]; exact p878zh_K_lipschitz a c b d A δ hA hδ ha hc hb hd hae hbe z hz r
  · rw [min_eq_right h]; exact p878zi_K_factorial_lipschitz a c b d A δ hA hδ ha hc hb hd hae hbe z hz r

theorem p878zi_Q_lipschitz {N : ℕ} (a c b d : Fin N → ℝ)
    (A δ : ℝ) (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ A) (hc : ∀ i, |c i| ≤ A)
    (hb : ∀ i, |b i| ≤ A) (hd : ∀ i, |d i| ≤ A)
    (hae : ∀ i, |a i-c i| ≤ δ) (hbe : ∀ i, |b i-d i| ≤ δ)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878za_scalarTaylorCoefficient N a b z r-p878za_scalarTaylorCoefficient N c d z r| ≤ p878zi_LQ N A r*δ := by
  unfold p878zi_LQ
  rcases le_total (p878zh_LQ N A r) (p878zi_FQ A r) with h|h
  · rw [min_eq_left h]; exact p878zh_Q_lipschitz a c b d A δ hA hδ ha hc hb hd hae hbe z hz r
  · rw [min_eq_right h]; exact p878zi_Q_factorial_lipschitz a c b d A δ hA hδ ha hc hb hd hae hbe z hz r

theorem p878zi_LK_nonneg (N : ℕ) (A : ℝ) (hA : 0 ≤ A) (r : ℕ) :
    0 ≤ p878zi_LK N A r := by
  unfold p878zi_LK p878zi_FK
  exact le_min (p878zh_LK_nonneg N A hA r) (by positivity)

theorem p878zi_LQ_nonneg (N : ℕ) (A : ℝ) (hA : 0 ≤ A) (r : ℕ) :
    0 ≤ p878zi_LQ N A r := by
  unfold p878zi_LQ p878zi_FQ
  exact le_min (p878zh_LQ_nonneg N A hA r) (by positivity)


#print axioms p878zi_phase_norm
#print axioms p878zi_phase_choose
#print axioms p878zi_phase_sum
#print axioms p878zi_K_factorial_lipschitz
#print axioms p878zi_Q_factorial_lipschitz
#print axioms p878zi_K_lipschitz
#print axioms p878zi_Q_lipschitz
#print axioms p878zi_LK_nonneg
#print axioms p878zi_LQ_nonneg
end
end Lanzarini
