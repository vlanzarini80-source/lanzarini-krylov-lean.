import P87_8zf_Gauge
open Filter
open scoped ENNReal Topology
namespace Lanzarini
noncomputable section

-- One iff: the same data sufficient for reconstruction are also necessary.
theorem p878zf_even_jet_equiv (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1)) :
    (∀ m, 1 ≤ m → iteratedDeriv (2*m) (p878ze_K a b) 0 =
      iteratedDeriv (2*m) (p878ze_K c d) 0 ∧
      iteratedDeriv (2*m) (p878ze_Q a b) 0 = iteratedDeriv (2*m) (p878ze_Q c d) 0) ↔
      p878zf_GaugeEq a c b d := by
  constructor
  · intro h
    exact p878ze_semiInfinite_identification a c b d C R hC hR hCR ha hc hb hd hbp hdp
      (fun m hm => (h m hm).1) (fun m hm => (h m hm).2)
  · intro h m _
    exact p878zf_gauge_jets a c b d C R hC hR hCR ha hc hb hd h (2*m)

theorem p878zf_all_jet_equiv (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1)) :
    (∀ r, iteratedDeriv r (p878ze_K a b) 0 = iteratedDeriv r (p878ze_K c d) 0 ∧
      iteratedDeriv r (p878ze_Q a b) 0 = iteratedDeriv r (p878ze_Q c d) 0) ↔
      p878zf_GaugeEq a c b d := by
  constructor
  · intro h
    exact (p878zf_even_jet_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp).mp
      (fun m _ => h (2*m))
  · intro hg r
    exact p878zf_gauge_jets a c b d C R hC hR hCR ha hc hb hd hg r

theorem p878zf_germ_equiv (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1)) :
    (p878ze_K a b =ᶠ[𝓝 0] p878ze_K c d ∧ p878ze_Q a b =ᶠ[𝓝 0] p878ze_Q c d) ↔
      p878zf_GaugeEq a c b d := by
  constructor
  · rintro ⟨hk,hq⟩
    exact (p878zf_all_jet_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp).mp
      (fun r => ⟨hk.iteratedDeriv_eq r,hq.iteratedDeriv_eq r⟩)
  · exact p878zf_gauge_germ a c b d C R hC hR hCR ha hc hb hd

theorem p878zf_coeff_equiv (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1)) :
    (p878ze_KCoeff a b=p878ze_KCoeff c d ∧ p878ze_QCoeff a b=p878ze_QCoeff c d) ↔
      p878zf_GaugeEq a c b d := by
  constructor
  · rintro ⟨hk,hq⟩
    obtain ⟨_,_,ka,qa⟩ := p878ze_KQ_analytic_jet a b C R hC hR hCR ha hb
    obtain ⟨_,_,kc,qc⟩ := p878ze_KQ_analytic_jet c d C R hC hR hCR hc hd
    apply (p878zf_all_jet_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp).mp
    intro r
    have hkr := congrFun hk r
    have hqr := congrFun hq r
    rw [ka r,kc r] at hkr
    rw [qa r,qc r] at hqr
    have hn : (r.factorial:ℝ) ≠ 0 := by positivity
    exact ⟨(div_left_inj' hn).mp hkr,(div_left_inj' hn).mp hqr⟩
  · exact p878zf_gauge_coeffs a c b d C R hC hR hCR ha hc hb hd

theorem p878zf_interval_equiv (a c b d : ℕ → ℝ) (C R : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hc : ∀ n : ℕ, |c n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hd : ∀ n : ℕ, |d n| ≤ C*((n:ℝ)+1))
    (hbp : ∀ n : ℕ, 0 < b (n+1)) (hdp : ∀ n : ℕ, 0 < d (n+1)) :
    (∀ t : ℝ, 3*C*|t| < 1 → p878ze_K a b t=p878ze_K c d t ∧
      p878ze_Q a b t=p878ze_Q c d t) ↔ p878zf_GaugeEq a c b d := by
  constructor
  · intro h
    have he : ∀ᶠ t : ℝ in 𝓝 0, p878ze_K a b t=p878ze_K c d t ∧
        p878ze_Q a b t=p878ze_Q c d t := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) hR] with t ht
      apply h t
      have ht' : |t| < R := by simpa [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
      exact (mul_le_mul_of_nonneg_left ht'.le (by positivity)).trans_lt hCR
    exact (p878zf_germ_equiv a c b d C R hC hR hCR ha hc hb hd hbp hdp).mp
      ⟨he.mono fun _ h => h.1,he.mono fun _ h => h.2⟩
  · exact p878zf_gauge_interval a c b d C R hC hR hCR ha hc hb hd

#print axioms p878zf_even_jet_equiv
#print axioms p878zf_all_jet_equiv
#print axioms p878zf_germ_equiv
#print axioms p878zf_coeff_equiv
#print axioms p878zf_interval_equiv
end
end Lanzarini
