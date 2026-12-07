import P86_3j12_CompleteChainRule

namespace Lanzarini
noncomputable section
open PowerSeries

theorem p86_3j13_subst_constant (f g : PowerSeries ℝ)
    (hg : constantCoeff g = 0) :
    coeff 0 (f.subst g) = coeff 0 f := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  rw [p86_3j11_subst_trunc_coeff f g hg 1 0 (by omega),
    PowerSeries.trunc_one_left, Polynomial.coe_C]
  have hc : (PowerSeries.C (coeff 0 f) : PowerSeries ℝ).subst g =
      PowerSeries.C (coeff 0 f) := by
    rw [← PowerSeries.coe_substAlgHom hs]
    exact (PowerSeries.substAlgHom hs).commutes _
  rw [hc, PowerSeries.coeff_C, if_pos rfl]

theorem p86_3j13_linear_unique (g y v : PowerSeries ℝ)
    (h0 : coeff 0 y = coeff 0 v)
    (hy : derivative ℝ y = y*g)
    (hv : derivative ℝ v = v*g) : y = v := by
  have step (u : PowerSeries ℝ) (hu : derivative ℝ u = u*g) (n : ℕ) :
      ((n:ℝ)+1)*coeff (n+1) u =
        ∑ i ∈ Finset.range (n+1), coeff (n-i) g * coeff i u := by
    have e := congrArg (coeff n) hu
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at e
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i u * coeff j g)] at e
    simpa [mul_comm] using e
  ext n
  exact p86_3j10_linear_unique (fun i => coeff i g)
    (fun i => coeff i y) (fun i => coeff i v) h0 (step y hy) (step v hv) n

theorem p86_3j13_amplitude_bridge (A B : ℝ) (z h H : PowerSeries ℝ)
    (hz0 : constantCoeff z = 0)
    (hh0 : coeff 0 h = 1) (hH0 : coeff 0 H = 1)
    (hz : derivative ℝ z = 1 - C A * z^2)
    (hh : derivative ℝ h = -(C (A+B))*z*h)
    (hH : (1-C A*X)*derivative ℝ H = -(C (A+B))*H) :
    h^2 = H.subst (z^2) := by
  have hg : constantCoeff (z^2) = 0 := by simp [hz0]
  have hs : HasSubst (z^2) := HasSubst.of_constantCoeff_zero' hg
  let S := PowerSeries.substAlgHom (R := ℝ) hs
  have e := congrArg S hH
  have hc (a : ℝ) : S (C a) = C a := S.commutes a
  have hx : S X = z^2 := PowerSeries.substAlgHom_X hs
  simp only [map_mul, map_sub, map_one, map_neg, hc, hx] at e
  dsimp only [S] at e
  rw [PowerSeries.coe_substAlgHom hs] at e
  apply p86_3j13_linear_unique (-(C (A+B))*z*2)
  · rw [p86_3j13_subst_constant H (z^2) hg, hH0]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hh0 ⊢
    rw [map_pow, hh0, one_pow]
  · rw [(derivative ℝ).leibniz_pow, hh]
    simp [nsmul_eq_mul, smul_eq_mul]
    <;> ring
  · rw [p86_3j12_chain H (z^2) hg, (derivative ℝ).leibniz_pow, hz]
    simp [nsmul_eq_mul, smul_eq_mul]
    calc
      _ = ((1-C A*z^2)*(derivative ℝ H).subst (z^2))*z*2 := by ring
      _ = _ := by rw [e, map_add]; ring

#print axioms p86_3j13_subst_constant
#print axioms p86_3j13_linear_unique
#print axioms p86_3j13_amplitude_bridge
end
end Lanzarini
