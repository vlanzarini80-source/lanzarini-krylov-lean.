import P87_8zi_Factorial
namespace Lanzarini
noncomputable section
open scoped BigOperators

-- A weighted l1 column bound implies the stated l2 estimate as well.
theorem p878zk_number_column {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hband : p878zd_Banded H) (hH : ∀ i j, ‖H i j‖ ≤ 1) (k : ℕ)
    (z : Fin N) (hz : z.val=0) :
    ∑ i, (i.val:ℝ)*‖(H^k) i z‖ ≤ (k:ℝ)*(3:ℝ)^k := by
  calc
    _ ≤ ∑ i, (k:ℝ)*‖(H^k) i z‖ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val ≤ k
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (norm_nonneg _)
      · rw [p878zb_band H hband z i hz k (by omega),norm_zero,mul_zero,mul_zero]
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using p878zh_column_power H hband 1 le_rfl hH k z

theorem p878zk_K_coeff_bound {N : ℕ} (a b : Fin N → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878zd_Kcoeff N a b z r| ≤ (r:ℝ)*6^r/(r.factorial:ℝ) := by
  let H := jacobiComplex N a b
  have hband := p878za_jacobiComplex_band N a b
  have hH := p878zg_jacobi_bound a b 1 zero_le_one ha hb
  have hp (k : ℕ) : ∑ i, ‖(H^k) i z‖ ≤ (3:ℝ)^k := by
    simpa using p878zh_column_power H hband 1 le_rfl hH k z
  have hpoint (k : ℕ) (i : Fin N) : ‖(H^k) i z‖ ≤ (3:ℝ)^k :=
    (Finset.single_le_sum (fun j _ => norm_nonneg ((H^k) j z)) (Finset.mem_univ i)).trans (hp k)
  unfold p878zd_Kcoeff
  apply (Complex.abs_re_le_norm _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖∑ i : Fin N, (i.val:ℂ)*p878zb_phase k (r-k)*p878zd_U H z i k (r-k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖p878zb_phase k (r-k)‖*((r:ℝ)*(3:ℝ)^r) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i, ‖p878zb_phase k (r-k)‖*((i.val:ℝ)*‖(H^k) i z‖*(3:ℝ)^(r-k)) := by
          apply Finset.sum_le_sum
          intro i _
          simp only [p878zd_U,norm_mul,norm_star,Complex.norm_natCast]
          calc
            _ = ‖p878zb_phase k (r-k)‖*((i.val:ℝ)*‖(H^k) i z‖*‖(H^(r-k)) i z‖) := by ring
            _ ≤ _ := by gcongr; exact hpoint (r-k) i
        _ = ‖p878zb_phase k (r-k)‖*((∑ i, (i.val:ℝ)*‖(H^k) i z‖)*(3:ℝ)^(r-k)) := by rw [Finset.sum_mul,Finset.mul_sum]
        _ ≤ ‖p878zb_phase k (r-k)‖*((k:ℝ)*(3:ℝ)^k*(3:ℝ)^(r-k)) := by
          gcongr
          exact p878zk_number_column H hband hH k z hz
        _ = ‖p878zb_phase k (r-k)‖*((k:ℝ)*(3:ℝ)^r) := by rw [mul_assoc, ←pow_add,Nat.add_sub_of_le hkr]
        _ ≤ _ := by gcongr
    _ = _ := by
      rw [←Finset.sum_mul,p878zi_phase_sum]
      rw [show (6:ℝ) = 2*3 by norm_num,mul_pow]
      ring

theorem p878zk_Q_coeff_bound {N : ℕ} (a b : Fin N → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878za_scalarTaylorCoefficient N a b z r| ≤ (r:ℝ)*6^r/(r.factorial:ℝ) := by
  let H := jacobiComplex N a b
  have hband := p878za_jacobiComplex_band N a b
  have hH := p878zg_jacobi_bound a b 1 zero_le_one ha hb
  have hp (k : ℕ) : ∑ i, ‖(H^k) i z‖ ≤ (3:ℝ)^k := by
    simpa using p878zh_column_power H hband 1 le_rfl hH k z
  unfold p878za_scalarTaylorCoefficient
  rw [abs_neg]
  apply (Complex.abs_re_le_norm _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖∑ i : Fin N, ∑ j : Fin N,
      (((i.val:ℂ)+(j.val:ℂ))/2*p878zb_phase k (r-k))*
      (star ((H^k) i z)*H i j*((H^(r-k)) j z))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖p878zb_phase k (r-k)‖*((r:ℝ)*(3:ℝ)^r) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i, ∑ j, ((r:ℝ)*‖p878zb_phase k (r-k)‖)*(‖(H^k) i z‖*‖(H^(r-k)) j z‖) := by
          apply Finset.sum_le_sum
          intro i _
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro j _
          by_cases hi : i.val ≤ r
          · by_cases hj : j.val ≤ r
            · have hwi : ‖(i.val:ℂ)‖ ≤ (r:ℝ) := by simp; exact_mod_cast hi
              have hwj : ‖(j.val:ℂ)‖ ≤ (r:ℝ) := by simp; exact_mod_cast hj
              have hw : ‖((i.val:ℂ)+(j.val:ℂ))/2‖ ≤ (r:ℝ) := by
                rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
                apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
                linarith [norm_add_le (i.val:ℂ) (j.val:ℂ)]
              simp only [norm_mul,norm_star]
              calc
                _ ≤ ((r:ℝ)*‖p878zb_phase k (r-k)‖)*(‖(H^k) i z‖*1*‖(H^(r-k)) j z‖) := by gcongr; exact hH i j
                _ = _ := by ring
            · have hv : r-k < j.val := by omega
              rw [p878zb_band H hband z j hz (r-k) hv]
              simp
          · have hv : k < i.val := by omega
            rw [p878zb_band H hband z i hz k hv]
            simp
        _ = ((r:ℝ)*‖p878zb_phase k (r-k)‖)*((∑ i, ‖(H^k) i z‖)*(∑ j, ‖(H^(r-k)) j z‖)) := by
          calc
            _ = ∑ i, (((r:ℝ)*‖p878zb_phase k (r-k)‖)*‖(H^k) i z‖)*(∑ j, ‖(H^(r-k)) j z‖) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
            _ = _ := by rw [←Finset.sum_mul,←Finset.mul_sum]; ring
        _ ≤ ((r:ℝ)*‖p878zb_phase k (r-k)‖)*((3:ℝ)^k*(3:ℝ)^(r-k)) := by gcongr <;> apply hp
        _ = _ := by rw [←pow_add,Nat.add_sub_of_le hkr]; ring
    _ = _ := by
      rw [←Finset.sum_mul,p878zi_phase_sum]
      rw [show (6:ℝ) = 2*3 by norm_num,mul_pow]
      ring

#print axioms p878zk_number_column
#print axioms p878zk_K_coeff_bound
#print axioms p878zk_Q_coeff_bound
end
end Lanzarini
