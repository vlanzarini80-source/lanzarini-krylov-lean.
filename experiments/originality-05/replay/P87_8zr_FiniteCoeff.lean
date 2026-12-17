import P87_8zr_ColumnPhysical
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem p878zr_jacobi_band {N : ℕ} (a b : Fin N → ℝ) (i j : Fin N)
    (h : i.val > j.val+1 ∨ j.val > i.val+1) : p878zr_jacobi a b i j=0 := by
  have he : i≠j := by intro e; subst j; omega
  have h1 : i.val+1≠j.val := by omega
  have h2 : j.val+1≠i.val := by omega
  simp [p878zr_jacobi,he,h1,h2]

theorem p878zr_band_power {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hb : ∀ i j : Fin N, i.val > j.val+1 ∨ j.val > i.val+1 → H i j=0)
    (z : Fin N) (hz : z.val=0) (k : ℕ) (i : Fin N) (hi : k < i.val) :
    (H^k) i z=0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    have hn : i≠z := by intro e; subst i; omega
    simp [hn]
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : k < j.val
    · rw [ih j hj,mul_zero]
    · rw [hb i j (Or.inl (by omega)),zero_mul]

theorem p878zr_entry_bound {N : ℕ} (a b : Fin N → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) (i j : Fin N) :
    ‖p878zr_jacobi a b i j‖ ≤ 1 := by
  unfold p878zr_jacobi
  rw [Complex.norm_real,Real.norm_eq_abs]
  split
  · exact ha i
  · split
    · exact hb i
    · split
      · exact hb j
      · norm_num

def p878zr_phase (k l : ℕ) : ℂ :=
  star ((-Complex.I)^k/(k.factorial:ℂ)) * ((-Complex.I)^l/(l.factorial:ℂ))

def p878zr_U {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z i : Fin N) (k l : ℕ) :=
  star ((A^k) i z) * ((A^l) i z)

def p878zr_Kcoeff (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (r+1), ∑ i : Fin N,
    (i.val:ℂ)*p878zr_phase k (r-k)*p878zr_U (p878zr_jacobi a b) z i k (r-k)).re

def p878zr_Qcoeff (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) : ℝ :=
  -(∑ k ∈ Finset.range (r+1), ∑ i : Fin N, ∑ j : Fin N,
    (((i.val:ℂ)+(j.val:ℂ))/2 * p878zr_phase k (r-k)) *
      (star ((p878zr_jacobi a b ^ k) i z) * p878zr_jacobi a b i j *
        ((p878zr_jacobi a b ^ (r-k)) j z))).re

theorem p878zr_phase_norm (k l : ℕ) :
    ‖p878zr_phase k l‖ = 1/((k.factorial:ℝ)*(l.factorial:ℝ)) := by
  simp [p878zr_phase,norm_mul,norm_div,norm_pow,div_mul_div_comm]

theorem p878zr_phase_choose (r k : ℕ) (hk : k ≤ r) :
    ‖p878zr_phase k (r-k)‖ = (r.choose k:ℝ)/(r.factorial:ℝ) := by
  rw [p878zr_phase_norm]
  have h : (r.choose k:ℝ)*(k.factorial:ℝ)*((r-k).factorial:ℝ) = (r.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp
  nlinarith only [h]

theorem p878zr_phase_sum (r : ℕ) :
    ∑ k ∈ Finset.range (r+1), ‖p878zr_phase k (r-k)‖ = (2:ℝ)^r/(r.factorial:ℝ) := by
  calc
    _ = ∑ k ∈ Finset.range (r+1), (r.choose k:ℝ)/(r.factorial:ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact p878zr_phase_choose r k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by
      simp only [div_eq_mul_inv,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose]
      norm_cast

theorem p878zr_K_coeff_bound {N : ℕ} (a b : Fin N → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : ∀ i, |a i| ≤ t) (hb : ∀ i, |b i| ≤ 1)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878zr_Kcoeff N a b z r| ≤ (r:ℝ)*(2*(2+t))^r/(r.factorial:ℝ) := by
  let H := p878zr_jacobi a b
  have hband := p878zr_jacobi_band a b
  have hH := p878zr_entry_bound a b (fun i => (ha i).trans ht1) hb
  have hcol (j : Fin N) : ∑ i, ‖H i j‖ ≤ 2+t := p878zr_jacobi_small_column a b t ha hb j
  have hp (k : ℕ) : ∑ i, ‖(H^k) i z‖ ≤ (2+t)^k := by
    exact p878zr_column_power_core H (2+t) (by linarith) hcol k z
  have hpoint (k : ℕ) (i : Fin N) : ‖(H^k) i z‖ ≤ (2+t)^k :=
    (Finset.single_le_sum (fun j _ => norm_nonneg ((H^k) j z)) (Finset.mem_univ i)).trans (hp k)
  unfold p878zr_Kcoeff
  apply (Complex.abs_re_le_norm _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖∑ i : Fin N, (i.val:ℂ)*p878zr_phase k (r-k)*p878zr_U H z i k (r-k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖p878zr_phase k (r-k)‖*((r:ℝ)*(2+t)^r) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i, ‖p878zr_phase k (r-k)‖*((i.val:ℝ)*‖(H^k) i z‖*(2+t)^(r-k)) := by
          apply Finset.sum_le_sum
          intro i _
          simp only [p878zr_U,norm_mul,norm_star,Complex.norm_natCast]
          calc
            _ = ‖p878zr_phase k (r-k)‖*((i.val:ℝ)*‖(H^k) i z‖*‖(H^(r-k)) i z‖) := by ring
            _ ≤ _ := by gcongr; exact hpoint (r-k) i
        _ = ‖p878zr_phase k (r-k)‖*((∑ i, (i.val:ℝ)*‖(H^k) i z‖)*(2+t)^(r-k)) := by rw [Finset.sum_mul,Finset.mul_sum]
        _ ≤ ‖p878zr_phase k (r-k)‖*((k:ℝ)*(2+t)^k*(2+t)^(r-k)) := by
          gcongr
          exact p878zr_number_core H (2+t) (by linarith) hcol k z (fun i hi => p878zr_band_power H hband z hz k i hi)
        _ = ‖p878zr_phase k (r-k)‖*((k:ℝ)*(2+t)^r) := by rw [mul_assoc, ←pow_add,Nat.add_sub_of_le hkr]
        _ ≤ _ := by gcongr
    _ = _ := by
      rw [←Finset.sum_mul,p878zr_phase_sum]
      rw [mul_pow]
      ring

theorem p878zr_Q_coeff_bound {N : ℕ} (a b : Fin N → ℝ)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : ∀ i, |a i| ≤ t) (hb : ∀ i, |b i| ≤ 1)
    (z : Fin N) (hz : z.val=0) (r : ℕ) :
    |p878zr_Qcoeff N a b z r| ≤ (r:ℝ)*(2*(2+t))^r/(r.factorial:ℝ) := by
  let H := p878zr_jacobi a b
  have hband := p878zr_jacobi_band a b
  have hH := p878zr_entry_bound a b (fun i => (ha i).trans ht1) hb
  have hcol (j : Fin N) : ∑ i, ‖H i j‖ ≤ 2+t := p878zr_jacobi_small_column a b t ha hb j
  have hp (k : ℕ) : ∑ i, ‖(H^k) i z‖ ≤ (2+t)^k := by
    exact p878zr_column_power_core H (2+t) (by linarith) hcol k z
  unfold p878zr_Qcoeff
  rw [abs_neg]
  apply (Complex.abs_re_le_norm _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖∑ i : Fin N, ∑ j : Fin N,
      (((i.val:ℂ)+(j.val:ℂ))/2*p878zr_phase k (r-k))*
      (star ((H^k) i z)*H i j*((H^(r-k)) j z))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖p878zr_phase k (r-k)‖*((r:ℝ)*(2+t)^r) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ i, ∑ j, ((r:ℝ)*‖p878zr_phase k (r-k)‖)*(‖(H^k) i z‖*‖(H^(r-k)) j z‖) := by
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
                _ ≤ ((r:ℝ)*‖p878zr_phase k (r-k)‖)*(‖(H^k) i z‖*1*‖(H^(r-k)) j z‖) := by gcongr; exact hH i j
                _ = _ := by ring
            · have hv : r-k < j.val := by omega
              rw [p878zr_band_power H hband z hz (r-k) j hv]
              simp
          · have hv : k < i.val := by omega
            rw [p878zr_band_power H hband z hz k i hv]
            simp
        _ = ((r:ℝ)*‖p878zr_phase k (r-k)‖)*((∑ i, ‖(H^k) i z‖)*(∑ j, ‖(H^(r-k)) j z‖)) := by
          calc
            _ = ∑ i, (((r:ℝ)*‖p878zr_phase k (r-k)‖)*‖(H^k) i z‖)*(∑ j, ‖(H^(r-k)) j z‖) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
            _ = _ := by rw [←Finset.sum_mul,←Finset.mul_sum]; ring
        _ ≤ ((r:ℝ)*‖p878zr_phase k (r-k)‖)*((2+t)^k*(2+t)^(r-k)) := by gcongr <;> apply hp
        _ = _ := by rw [←pow_add,Nat.add_sub_of_le hkr]; ring
    _ = _ := by
      rw [←Finset.sum_mul,p878zr_phase_sum]
      rw [mul_pow]
      ring


end
end Lanzarini
