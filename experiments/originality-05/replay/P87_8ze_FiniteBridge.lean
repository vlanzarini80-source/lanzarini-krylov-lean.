import P87_8ze_Locality
import P87_8ze_FiniteImports
import P87_8zb_Inner
open Filter
open scoped ENNReal Topology BigOperators Matrix.Norms.Operator
namespace Lanzarini
noncomputable section

set_option maxHeartbeats 600000 in
theorem p878ze_cut_series_matrix (M : ℕ) (a b : ℕ → ℝ) (z : Fin M) (hz : z.val=0)
    (C : ℝ) (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) (s : ℕ) (i : Fin M) :
    p873_series a (p877_cut_b M b) (t:ℂ) s i.val =
      (jacobiComplex M (p878_finA M a) (p878_finB M b)^s).mulVec
        (jacobiState M (p878_finA M a) (p878_finB M b) t (fun j => if j=z then 1 else 0)) i := by
  let A := p878_finA M a
  let B := p878_finB M b
  let H := jacobiComplex M A B
  let ψ := jacobiState M A B t (fun j => if j=z then 1 else 0)
  have hs := (p875_eval i.val).hasSum (p871_shifted_series a (p877_cut_b M b) C hC ha
    (p877_cut_growth M b C hC hb) (t:ℂ) ht s).hasSum
  have hj (j : Fin M) : HasSum (fun k : ℕ => (t:ℂ)^k*p878z_ampCoeff M A B j z k) (ψ j) := by
    change HasSum _ (jacobiState M A B t (fun j => if j=z then 1 else 0) j)
    rw [p878z_state_series]
    exact (p878z_amp_coeff_summable M A B j z t).hasSum
  have hf := hasSum_sum (s:=Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset (Fin M))) =>
    (hj j).mul_left ((H^s) i j))
  change HasSum _ ((H^s).mulVec ψ i) at hf
  have he : (fun k => p875_eval i.val (((-Complex.I*(t:ℂ))^k/(k.factorial:ℂ)) •
      p871_powerL2 a (p877_cut_b M b) (k+s))) =
      (fun k => ∑ j : Fin M, (H^s) i j*((t:ℂ)^k*p878z_ampCoeff M A B j z k)) := by
    funext k
    change ((-Complex.I*(t:ℂ))^k/(k.factorial:ℂ)) *
      p871_power a (p877_cut_b M b) (k+s) i.val = _
    rw [p878_cut_matrix_power M a b z hz]
    change ((-Complex.I*(t:ℂ))^k/(k.factorial:ℂ)) * (H^(k+s)) i z = _
    rw [Nat.add_comm k s, pow_add,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [p878zb_amp]
    change _ = (H^s) i j*((t:ℂ)^k*(((-Complex.I)^k/(k.factorial:ℂ))*(H^k) j z))
    rw [mul_pow]
    ring
  rw [he] at hs
  exact hs.unique hf

theorem p878ze_cut_series_support (M : ℕ) (hM : 0 < M) (a b : ℕ → ℝ)
    (C : ℝ) (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (s n : ℕ) (hn : M ≤ n) :
    p873_series a (p877_cut_b M b) z s n = 0 := by
  have hs := (p875_eval n).hasSum (p871_shifted_series a (p877_cut_b M b) C hC ha
    (p877_cut_growth M b C hC hb) z hz s).hasSum
  have he : (fun k => p875_eval n (((-Complex.I*z)^k/(k.factorial:ℂ)) •
    p871_powerL2 a (p877_cut_b M b) (k+s))) = (fun _ : ℕ => (0:ℂ)) := by
    funext k
    change ((-Complex.I*z)^k/(k.factorial:ℂ)) * p871_power a (p877_cut_b M b) (k+s) n = 0
    rw [p877_cut_power_eq M hM a b, p877_trunc_zero_above M a b (k+s) n hn,mul_zero]
  rw [he] at hs
  exact hs.unique (hasSum_zero)

theorem p878ze_cut_mix_matrix (M : ℕ) (a b : ℕ → ℝ) (z : Fin M) (hz : z.val=0)
    (C : ℝ) (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) (s : ℕ) :
    p878ze_mix a (p877_cut_b M b) s t =
      ∑ i : Fin M, (i.val:ℂ)*star (jacobiState M (p878_finA M a) (p878_finB M b) t
        (fun j => if j=z then 1 else 0) i)*
      (jacobiComplex M (p878_finA M a) (p878_finB M b)^s).mulVec
        (jacobiState M (p878_finA M a) (p878_finB M b) t (fun j => if j=z then 1 else 0)) i := by
  rw [p878ze_mix_coordinate a (p877_cut_b M b) C hC ha (p877_cut_growth M b C hC hb) s t ht]
  rw [tsum_eq_sum (s:=Finset.range M)]
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [p878ze_cut_series_matrix M a b z hz C hC ha hb t ht 0 i,
      p878ze_cut_series_matrix M a b z hz C hC ha hb t ht s i]
    simp
  · intro n hn
    rw [p878ze_cut_series_support M (by omega : 0 < M) a b C hC ha hb (t:ℂ) ht s n (by
      exact Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))),mul_zero]

theorem p878ze_cut_KQ (M : ℕ) (a b : ℕ → ℝ) (z : Fin M) (hz : z.val=0)
    (C : ℝ) (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) :
    p878ze_K a (p877_cut_b M b) t = p878zd_K M (p878_finA M a) (p878_finB M b) z t ∧
    p878ze_Q a (p877_cut_b M b) t = p878zd_Qcenter M (p878_finA M a) (p878_finB M b) z t := by
  let A := p878_finA M a
  let B := p878_finB M b
  let ψ := jacobiState M A B t (fun j => if j=z then 1 else 0)
  have hK : p878ze_K a (p877_cut_b M b) t = p878zd_K M A B z t := by
    unfold p878ze_K
    rw [p878ze_cut_mix_matrix M a b z hz C hC ha hb t ht 0]
    change (∑ i : Fin M, (i.val:ℂ)*star (ψ i)*(jacobiComplex M A B^0).mulVec ψ i).re = _
    simp only [pow_zero,Matrix.one_mulVec]
    unfold p878zd_K krylovComplexityAt krylovComplexity
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ((i.val:ℂ)*star (ψ i)*ψ i).re = _
    rw [mul_assoc,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.mul_re]
    simp [ψ]
  refine ⟨hK,?_⟩
  unfold p878ze_Q p878zd_Qcenter
  rw [hK,p878ze_cut_mix_matrix M a b z hz C hC ha hb t ht 1]
  change -(∑ i : Fin M, (i.val:ℂ)*star (ψ i)*(jacobiComplex M A B^1).mulVec ψ i).re +
    a 0*p878zd_K M A B z t = p878zb_Q M A B z t + A z*p878zd_K M A B z t
  rw [pow_one]
  have hAz : A z = a 0 := by simp [A,p878_finA,hz]
  rw [hAz]
  congr 1
  change -(∑ i : Fin M, (i.val:ℂ)*star (ψ i)*(jacobiComplex M A B).mulVec ψ i).re =
    -(∑ i : Fin M, ∑ j : Fin M, (((i.val:ℂ)+j.val)/2 * jacobiComplex M A B i j) *
      (star (ψ i)*ψ j)).re
  rw [p878zb_inner A B ψ]
  congr 1
  unfold jacobiInner
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [krylovNumberOperator_mulVec]
  change (i.val:ℂ)*star (ψ i)*(jacobiComplex M A B).mulVec ψ i =
    star ((i.val:ℂ)*ψ i)*(jacobiComplex M A B).mulVec ψ i
  rw [star_mul,star_natCast]
  ring

theorem p878ze_finite_jets (M : ℕ) (a b : ℕ → ℝ) (z : Fin M) (hz : z.val=0)
    (C R : ℝ) (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (r : ℕ) (hr : r+1 < M) :
    iteratedDeriv r (p878ze_K a b) 0 = iteratedDeriv r (p878zd_K M (p878_finA M a) (p878_finB M b) z) 0 ∧
    iteratedDeriv r (p878ze_Q a b) 0 = iteratedDeriv r (p878zd_Qcenter M (p878_finA M a) (p878_finB M b) z) 0 := by
  have hM : 0 < M := by omega
  obtain ⟨hk,hq⟩ := p878ze_joint_cut_jets M hM a b C R hC hR hCR ha hb r hr
  have he : ∀ᶠ t : ℝ in 𝓝 0, p878ze_K a (p877_cut_b M b) t =
    p878zd_K M (p878_finA M a) (p878_finB M b) z t ∧ p878ze_Q a (p877_cut_b M b) t =
    p878zd_Qcenter M (p878_finA M a) (p878_finB M b) z t := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hR] with t ht
    apply p878ze_cut_KQ M a b z hz C hC ha hb t
    rw [Complex.norm_real,Real.norm_eq_abs]
    have h : |t| < R := by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    exact (mul_le_mul_of_nonneg_left h.le (by positivity)).trans_lt hCR
  have hek : p878ze_K a (p877_cut_b M b) =ᶠ[𝓝 0] p878zd_K M (p878_finA M a) (p878_finB M b) z := he.mono fun _ h => h.1
  have heq : p878ze_Q a (p877_cut_b M b) =ᶠ[𝓝 0] p878zd_Qcenter M (p878_finA M a) (p878_finB M b) z := he.mono fun _ h => h.2
  exact ⟨hk.symm.trans (hek.iteratedDeriv_eq r),hq.symm.trans (heq.iteratedDeriv_eq r)⟩

#print axioms p878ze_cut_series_matrix
#print axioms p878ze_cut_series_support
#print axioms p878ze_cut_mix_matrix
#print axioms p878ze_cut_KQ
#print axioms p878ze_finite_jets
end
end Lanzarini
