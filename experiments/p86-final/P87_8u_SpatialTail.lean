/- P87.8u candidate. NOT compiled. Independent of P87.8t-fix.
   Coordinate bound uniform on the closed complex disc, with exact
   spatial support cutoff: no term with k+s<n contributes. This is
   an intermediate result toward the spatial projector estimate. -/
import P87_5_Weighted
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

def p878u_shiftMajorant (C R : ℝ) (s k : ℕ) : ℝ :=
  (3*C)^s*((s+1).factorial:ℝ)*((k+(s+1)).choose (s+1):ℝ)*(3*C*R)^k

theorem p878u_spatial_coordinate_bound (a b : ℕ → ℝ)
    (C R : ℝ) (hC : 0 < C) (hR : 0 ≤ R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : ‖z‖ ≤ R) (s n : ℕ) :
    ‖p873_series a b z s n‖ ≤
      ∑' k : ℕ, if n ≤ k+s then p878u_shiftMajorant C R s k else 0 := by
  let f : ℕ → p871_L2 := fun k =>
    (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+s))
  let u : ℕ → ℂ := fun k => p875_eval n (f k)
  let v : ℕ → ℝ := fun k =>
    if n ≤ k+s then p878u_shiftMajorant C R s k else 0
  have hq : ‖3*C*R‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hCR
  have hmajor : Summable (p878u_shiftMajorant C R s) := by
    convert (summable_choose_mul_geometric_of_norm_lt_one (s+1) hq).mul_left
      ((3*C)^s*((s+1).factorial:ℝ)) using 1
    funext k
    unfold p878u_shiftMajorant
    ring
  have hv : Summable v := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hmajor
    · dsimp [v]
      split_ifs
      · unfold p878u_shiftMajorant
        positivity
      · exact le_rfl
    · dsimp [v]
      split_ifs
      · exact le_rfl
      · unfold p878u_shiftMajorant
        positivity
  have hz' : 3*C*‖z‖ < 1 :=
    (mul_le_mul_of_nonneg_left hz (by positivity)).trans_lt hCR
  have hf : Summable f := p871_shifted_series a b C hC ha hb z hz' s
  have hsum : HasSum u (p873_series a b z s n) := by
    exact (p875_eval n).hasSum hf.hasSum
  have hbnd (k : ℕ) : ‖u k‖ ≤ v k := by
    by_cases hn : n ≤ k+s
    · have hnorm : ‖u k‖ ≤ ‖f k‖ := by
        change ‖f k n‖ ≤ ‖f k‖
        exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (f k) n
      apply hnorm.trans
      simp only [v, if_pos hn]
      dsimp [f]
      rw [norm_smul,norm_div,norm_pow,norm_mul,norm_neg,Complex.norm_I,one_mul]
      have hfac : ‖(k.factorial:ℂ)‖ = (k.factorial:ℝ) := by simp
      rw [hfac]
      calc
        _ ≤ (‖z‖^k/(k.factorial:ℝ))*((3*C)^(k+s)*((k+s+1).factorial:ℝ)) :=
          mul_le_mul_of_nonneg_left (p871_norm_factorial a b C hC.le ha hb (k+s)) (by positivity)
        _ ≤ (R^k/(k.factorial:ℝ))*((3*C)^(k+s)*((k+s+1).factorial:ℝ)) := by
          gcongr
        _ = p878u_shiftMajorant C R s k := by
          have hc : ((k+(s+1)).choose (s+1):ℝ)*(k.factorial:ℝ)*((s+1).factorial:ℝ) =
              ((k+s+1).factorial:ℝ) := by
            exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k (s+1))
          rw [pow_add (3*C) k s,← hc]
          unfold p878u_shiftMajorant
          simp only [mul_pow]
          field_simp [show (k.factorial:ℝ) ≠ 0 by positivity] <;> ring
    · have hzero : p871_power a b (k+s) n = 0 :=
        p871_power_support a b (k+s) n (by omega)
      have hu0 : u k = 0 := by
        change ((-Complex.I*z)^k/(k.factorial:ℂ))*p871_power a b (k+s) n = 0
        rw [hzero,mul_zero]
      simp [v,hn,hu0]
  have hu : Summable (fun k => ‖u k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbnd hv
  calc
    ‖p873_series a b z s n‖ = ‖∑' k, u k‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' k, ‖u k‖ := norm_tsum_le_tsum_norm hu
    _ ≤ ∑' k, v k := hu.tsum_le_tsum hbnd hv

#print axioms p878u_spatial_coordinate_bound
end
end Lanzarini
