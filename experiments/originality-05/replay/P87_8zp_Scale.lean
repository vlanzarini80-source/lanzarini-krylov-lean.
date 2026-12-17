import P87_8zo_GlobalGate
namespace Lanzarini
noncomputable section
open scoped BigOperators

def p878zp_scale (s : ℝ) (a : ℕ → ℝ) : ℕ → ℝ := fun n => s*a n

theorem p878zp_power_scale (s : ℝ) (a b : ℕ → ℝ) (k n : ℕ) :
    p871_power (p878zp_scale s a) (p878zp_scale s b) k n =
      (s:ℂ)^k*p871_power a b k n := by
  induction k generalizing n with
  | zero => simp [p871_power]
  | succ k ih =>
    simp only [p871_power, p871_step, p878zp_scale, Complex.ofReal_mul, ih, pow_succ]
    split <;> ring

theorem p878zp_numbered_scale (s : ℝ) (a b : ℕ → ℝ) (m k : ℕ) :
    p877_numberedPower (p878zp_scale s a) (p878zp_scale s b) m k =
      (s:ℂ)^k • p877_numberedPower a b m k := by
  apply lp.ext
  funext n
  change _ * p871_power (p878zp_scale s a) (p878zp_scale s b) k n = _ * (_ * p871_power a b k n)
  rw [p878zp_power_scale]
  ring

theorem p878zp_shift_scale (s : ℝ) (a b : ℕ → ℝ) (m v k : ℕ) :
    p878_numberedShift (p878zp_scale s a) (p878zp_scale s b) m v k 1 =
      (s:ℂ)^(k+v) • p878_numberedShift a b m v k 1 := by
  unfold p878_numberedShift
  rw [p878zp_numbered_scale,smul_smul,smul_smul,mul_comm]

theorem p878zp_mix_scale (s : ℝ) (a b : ℕ → ℝ) (v r : ℕ) :
    p878ze_mixCoeff (p878zp_scale s a) (p878zp_scale s b) v r =
      (s:ℂ)^(r+v)*p878ze_mixCoeff a b v r := by
  unfold p878ze_mixCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pq hp
  have he := Finset.mem_antidiagonal.mp hp
  rw [p878zp_shift_scale,p878zp_shift_scale,inner_smul_left,inner_smul_right]
  simp only [map_pow,Complex.conj_ofReal,add_zero]
  rw [←mul_assoc,←pow_add,←Nat.add_assoc,he]

theorem p878zp_K_scale (s : ℝ) (a b : ℕ → ℝ) (r : ℕ) :
    p878ze_KCoeff (p878zp_scale s a) (p878zp_scale s b) r = s^r*p878ze_KCoeff a b r := by
  unfold p878ze_KCoeff
  rw [p878zp_mix_scale]
  simp [←Complex.ofReal_pow,Complex.mul_re]

theorem p878zp_Q_scale (s : ℝ) (a b : ℕ → ℝ) (r : ℕ) :
    p878ze_QCoeff (p878zp_scale s a) (p878zp_scale s b) r = s^(r+1)*p878ze_QCoeff a b r := by
  unfold p878ze_QCoeff
  rw [p878zp_mix_scale,p878zp_K_scale]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero,p878zp_scale,pow_succ]
  ring

theorem p878zp_scale_admissible (A β : ℝ) (hβ : 0 < β) (hβA : β ≤ A)
    (a b : ℕ → ℝ) (ha : p878zl_admissible 1 1 a b) :
    p878zl_admissible A β (p878zp_scale β a) (p878zp_scale β b) := by
  refine ⟨by simp [p878zp_scale,ha.1],?_,?_⟩
  · intro n
    rw [p878zp_scale,abs_mul,abs_of_pos hβ]
    have h := mul_le_mul_of_nonneg_left (ha.2.1 n) hβ.le
    linarith
  · intro n
    have h : b n=1 := le_antisymm (ha.2.2 n).2 (ha.2.2 n).1
    simp [p878zp_scale,h,hβA]

theorem p878zp_data_scale_bound (β R : ℝ) (hβ : 0 < β) (hR : 0 ≤ R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible 1 1 a b) (hc : p878zl_admissible 1 1 c d) :
    p878zl_dataDist R (p878zp_scale β a) (p878zp_scale β b) (p878zp_scale β c) (p878zp_scale β d) ≤
      max 1 β*p878zl_dataDist (β*R) a b c d := by
  let A := max 1 β
  have hA : 1 ≤ A := le_max_left _ _
  have hβA : β ≤ A := le_max_right _ _
  have h := p878zl_data_summable A β R hA hβ hR _ _ _ _
    (p878zp_scale_admissible A β hβ hβA a b ha) (p878zp_scale_admissible A β hβ hβA c d hc)
  have h' := (p878zl_data_summable 1 1 (β*R) (by norm_num) (by norm_num) (by positivity) a b c d ha hc).mul_left A
  unfold p878zl_dataDist
  rw [←tsum_mul_left]
  apply h.tsum_le_tsum _ h'
  intro r
  unfold p878zl_dataTerm p878zl_dataK p878zl_dataQ
  rw [p878zp_K_scale,p878zp_K_scale,p878zp_Q_scale,p878zp_Q_scale,←mul_sub,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hβ.le _),abs_of_nonneg (pow_nonneg hβ.le _),pow_succ,mul_pow]
  have h0 : 0 ≤ A := by linarith
  have hk := mul_le_mul_of_nonneg_right hA (abs_nonneg (p878ze_KCoeff a b r-p878ze_KCoeff c d r))
  have hq := mul_le_mul_of_nonneg_right hβA (abs_nonneg (p878ze_QCoeff a b r-p878ze_QCoeff c d r))
  calc
    _ = (|p878ze_KCoeff a b r-p878ze_KCoeff c d r|+β*|p878ze_QCoeff a b r-p878ze_QCoeff c d r|)*(β^r*R^r) := by ring
    _ ≤ (A*|p878ze_KCoeff a b r-p878ze_KCoeff c d r|+A*|p878ze_QCoeff a b r-p878ze_QCoeff c d r|)*(β^r*R^r) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ = _ := by ring

end
end Lanzarini
