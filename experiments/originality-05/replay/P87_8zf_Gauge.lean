import P87_8ze_Final
open Filter
open scoped ENNReal Topology
namespace Lanzarini
noncomputable section

-- Physical coefficients only. b 0 does not enter the Jacobi operator.
def p878zf_GaugeEq (a c b d : ℕ → ℝ) : Prop :=
  (∀ n, a n-c n=a 0-c 0) ∧ (∀ n, b (n+1)=d (n+1))

theorem p878zf_finite_Qcenter_gauge (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (e : ℝ) :
    p878zd_Qcenter N (fun i => a i+e) b z = p878zd_Qcenter N a b z := by
  funext t
  unfold p878zd_Qcenter
  rw [p878zd_Q_gauge,p878zd_K_gauge]
  ring

-- The converse uses the actual finite-cut derivative theorem, not any
-- assumption about the Taylor coefficients or their expected values.
theorem p878zf_gauge_jets (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hg : p878zf_GaugeEq a c b d) (r : ℕ) :
    iteratedDeriv r (p878ze_K a b) 0 = iteratedDeriv r (p878ze_K c d) 0 ∧
    iteratedDeriv r (p878ze_Q a b) 0 = iteratedDeriv r (p878ze_Q c d) 0 := by
  let M := r+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  have hz : z.val=0 := rfl
  have hr : r+1 < M := by dsimp [M]; omega
  have hA : p878_finA M a = fun i => p878_finA M c i+(a 0-c 0) := by
    funext i
    change a i.val=c i.val+(a 0-c 0)
    linarith [hg.1 i.val]
  have hB : p878_finB M b = p878_finB M d := by
    funext i
    exact hg.2 i.val
  have hK : p878zd_K M (p878_finA M a) (p878_finB M b) z =
      p878zd_K M (p878_finA M c) (p878_finB M d) z := by
    rw [hA,hB,p878zd_K_gauge]
  have hQ : p878zd_Qcenter M (p878_finA M a) (p878_finB M b) z =
      p878zd_Qcenter M (p878_finA M c) (p878_finB M d) z := by
    rw [hA,hB,p878zf_finite_Qcenter_gauge]
  obtain ⟨ka,qa⟩ := p878ze_finite_jets M a b z hz C R hC hR hCR ha hb r hr
  obtain ⟨kc,qc⟩ := p878ze_finite_jets M c d z hz C R hC hR hCR hc hd r hr
  rw [hK] at ka
  rw [hQ] at qa
  exact ⟨ka.trans kc.symm,qa.trans qc.symm⟩

theorem p878zf_gauge_coeffs (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hg : p878zf_GaugeEq a c b d) :
    p878ze_KCoeff a b=p878ze_KCoeff c d ∧ p878ze_QCoeff a b=p878ze_QCoeff c d := by
  obtain ⟨_,_,ka,qa⟩ := p878ze_KQ_analytic_jet a b C R hC hR hCR ha hb
  obtain ⟨_,_,kc,qc⟩ := p878ze_KQ_analytic_jet c d C R hC hR hCR hc hd
  constructor
  · funext r
    rw [ka r,kc r,(p878zf_gauge_jets a c b d C R hC hR hCR ha hc hb hd hg r).1]
  · funext r
    rw [qa r,qc r,(p878zf_gauge_jets a c b d C R hC hR hCR ha hc hb hd hg r).2]

-- Equality holds on the whole common certified convergence interval,
-- rather than just equality of finitely many derivatives.
theorem p878zf_gauge_interval (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hg : p878zf_GaugeEq a c b d) (t : ℝ) (ht : 3*C*|t| < 1) :
    p878ze_K a b t=p878ze_K c d t ∧ p878ze_Q a b t=p878ze_Q c d t := by
  have ht' : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  obtain ⟨kk,qq⟩ := p878zf_gauge_coeffs a c b d C R hC hR hCR ha hc hb hd hg
  obtain ⟨ka,qa⟩ := p878ze_KQ_hasSum a b C hC ha hb t ht'
  obtain ⟨kc,qc⟩ := p878ze_KQ_hasSum c d C hC hc hd t ht'
  rw [kk] at ka
  rw [qq] at qa
  exact ⟨ka.unique kc,qa.unique qc⟩

theorem p878zf_gauge_germ (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hg : p878zf_GaugeEq a c b d) :
    p878ze_K a b =ᶠ[𝓝 0] p878ze_K c d ∧ p878ze_Q a b =ᶠ[𝓝 0] p878ze_Q c d := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, p878ze_K a b t=p878ze_K c d t ∧ p878ze_Q a b t=p878ze_Q c d t := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hR] with t ht
    apply p878zf_gauge_interval a c b d C R hC hR hCR ha hc hb hd hg t
    have ht' : |t| < R := by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    exact (mul_le_mul_of_nonneg_left ht'.le (by positivity)).trans_lt hCR
  exact ⟨h.mono fun _ he => he.1,h.mono fun _ he => he.2⟩

#print axioms p878zf_GaugeEq
#print axioms p878zf_finite_Qcenter_gauge
#print axioms p878zf_gauge_jets
#print axioms p878zf_gauge_coeffs
#print axioms p878zf_gauge_interval
#print axioms p878zf_gauge_germ
end
end Lanzarini
