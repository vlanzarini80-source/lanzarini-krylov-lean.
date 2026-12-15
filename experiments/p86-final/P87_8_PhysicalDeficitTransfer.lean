import P87_7_Transfer
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section

def p878_variance (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  p877_moment a b 2 t - (p877_moment a b 1 t)^2

def p878_deficit (a b : ℕ → ℝ) (t : ℝ) : ℝ :=
  1 - (deriv (p877_moment a b 1) t)^2 / (4*(b 1)^2*p878_variance a b t)

theorem p878_variance_error (x y u v A B S t : ℝ) (L : ℕ)
    (hx : |x-y| ≤ A*|t|^L) (hu : |u-v| ≤ B*|t|^L)
    (hs : |x+y| ≤ S) (hS : 0 ≤ S) :
    |(u-x^2)-(v-y^2)| ≤ (B+A*S)*|t|^L := by
  have he : (u-x^2)-(v-y^2) = (u-v)-(x-y)*(x+y) := by ring
  rw [he]
  calc
    |(u-v)-(x-y)*(x+y)| ≤ |u-v| + |(x-y)*(x+y)| := abs_sub _ _
    _ = |u-v| + |x-y| * |x+y| := by rw [abs_mul]
    _ ≤ B*|t|^L+(A*|t|^L)*S := add_le_add hu
      (mul_le_mul hx hs (abs_nonneg _) (le_trans (abs_nonneg _) hx))
    _ = _ := by ring

theorem p878_variance_lower (V c E t : ℝ)
    (hc : 0 < c) (hE : 0 ≤ E)
    (hv : |V-c*t^2| ≤ E*|t|^4)
    (ht : E*|t|^2 ≤ c/2) :
    (c/2)*|t|^2 ≤ V := by
  have h := (abs_le.mp hv).1
  have hmul := mul_le_mul_of_nonneg_right ht (sq_nonneg |t|)
  rw [pow_add (|t|) 2 2] at h
  rw [sq_abs] at h hmul ⊢
  nlinarith only [h,hmul]

theorem p878_quotient_transfer (x y V W t A B S T c : ℝ) (L : ℕ)
    (ht : t ≠ 0) (hc : 0 < c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hv : c*|t|^2 ≤ V) (hw : c*|t|^2 ≤ W)
    (hd : |x-y| ≤ A*|t|^(L+1))
    (hs : |x+y| ≤ S*|t|)
    (hy : |y| ≤ T*|t|)
    (he : |V-W| ≤ B*|t|^(L+2)) :
    |x^2/V-y^2/W| ≤ (A*S/c+T^2*B/c^2)*|t|^L := by
  have hp : 0 < |t| := abs_pos.mpr ht
  have hV : 0 < V := (mul_pos hc (pow_pos hp _)).trans_le hv
  have hW : 0 < W := (mul_pos hc (pow_pos hp _)).trans_le hw
  have h1 : |x^2-y^2| ≤ A*S*|t|^(L+2) := by
    rw [show x^2-y^2 = (x-y)*(x+y) by ring, abs_mul]
    calc
      |x-y| * |x+y| ≤ (A*|t|^(L+1))*(S*|t|) :=
        mul_le_mul hd hs (abs_nonneg _) (by positivity)
      _ = _ := by rw [show L+2 = (L+1)+1 by omega, pow_succ]; ring
  have h2 : |y^2*(W-V)| ≤ T^2*B*|t|^(L+4) := by
    rw [abs_mul, abs_pow, abs_sub_comm W V]
    calc
      |y|^2*|V-W| ≤ (T*|t|)^2*(B*|t|^(L+2)) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy 2) he (abs_nonneg _) (sq_nonneg _)
      _ = _ := by rw [show L+4 = (L+2)+2 by omega, pow_add]; ring
  have hq1 : |(x^2-y^2)/V| ≤ (A*S/c)*|t|^L := by
    simpa only [zero_mul, sub_zero] using
      (p877_normalization_bound (x^2-y^2) V 0 t (A*S) c L ht hc (mul_nonneg hA hS) hv (by simpa using h1))
  have hVW : c^2*|t|^2*|t|^2 ≤ V*W := by
    have hh := mul_le_mul hv hw (by positivity : 0 ≤ c*|t|^2) hV.le
    convert hh using 1 <;> ring
  have hq2 : |y^2*(W-V)/(V*W)| ≤ (T^2*B/c^2)*|t|^L := by
    rw [abs_div, abs_of_pos (mul_pos hV hW)]
    apply (div_le_iff₀ (mul_pos hV hW)).2
    calc
      |y^2*(W-V)| ≤ T^2*B*|t|^(L+4) := h2
      _ = ((T^2*B/c^2)*|t|^L)*(c^2*|t|^2*|t|^2) := by
        rw [pow_add]; field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hVW (by positivity)
  have hid : x^2/V-y^2/W = (x^2-y^2)/V+y^2*(W-V)/(V*W) := by
    field_simp [hV.ne',hW.ne'] <;> ring
  rw [hid]
  calc
    |(x^2-y^2)/V+y^2*(W-V)/(V*W)| ≤
        |(x^2-y^2)/V| + |y^2*(W-V)/(V*W)| := by
          simpa only [Real.norm_eq_abs] using (norm_add_le ((x^2-y^2)/V) (y^2*(W-V)/(V*W)))
    _ ≤ _ := (add_le_add hq1 hq2).trans_eq (by ring)

#print axioms p878_variance_error
#print axioms p878_variance_lower
#print axioms p878_quotient_transfer
end
end Lanzarini
