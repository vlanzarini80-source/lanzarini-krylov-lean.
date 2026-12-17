import P87_8zm_Factorial
import P87_8zm_Holder
namespace Lanzarini
noncomputable section
open scoped Topology BigOperators
open Filter

-- Restricted to zero diagonal; no diagonal perturbation is allowed.
def originality02_edgeModulus (A β R : ℝ) (v : ℕ → ℝ) (Ω : ℝ → ℝ) : Prop :=
  Monotone Ω ∧ ∀ b d : ℕ → ℝ, p878zl_admissible A β p878zk_flat b →
    p878zl_admissible A β p878zk_flat d →
    p878zl_paramDist v v p878zk_flat b p878zk_flat d ≤ Ω (p878zl_dataDist R p878zk_flat b p878zk_flat d)

theorem originality02_edge_lower (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (v : ℕ → ℝ) (hw : p878zl_weights W v v) (Ω : ℝ → ℝ)
    (hΩ : originality02_edgeModulus A β R v Ω) (m : ℕ) :
    v m*(A-β) ≤ Ω (p878zm_tailBound A R m) := by
  obtain ⟨hd,hp⟩ := p878zl_edge_modulus_lower A β R W hA hβ hβA hR v v hw m
  exact hp.trans ((hΩ.2 _ _ (p878zl_edge_admissible A β hA hβA m)
    (p878zl_flat_admissible A β hA hβA)).trans (hΩ.1 (hd.trans (p878zm_tail_upper A R hA hR m))))

-- The bump affects only the bond at depth m+1 (the diagonal is zero).
theorem originality02_edge_escape (A β R : ℝ) (hA : 1≤A) (hβ : 0<β) (hβA : β≤A) (hR : 0≤R) :
    Tendsto (fun m : ℕ => p878zl_dataDist R p878zk_flat (p878zl_bumpEdge A β m)
      p878zk_flat (p878zl_baseEdge β)) atTop (𝓝 0) := by
  apply squeeze_zero (fun m => p878zl_data_nonneg R hR _ _ _ _) (fun m => p878zl_edge_tail A β R hA hβ hβA hR m)
  exact (p878zl_majorant_tail_tendsto A R).comp (tendsto_atTop_atTop.mpr (fun n => ⟨n,fun m hm => by omega⟩))

-- Non-continuity in unweighted sup follows already along this edge family.
theorem originality02_no_edge_local (A β R : ℝ) (hA : 1≤A) (hβ : 0<β) (hβA : β<A) (hR : 0≤R) :
    ¬ (∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ b : ℕ→ℝ,
      p878zl_admissible A β p878zk_flat b →
      p878zl_dataDist R p878zk_flat b p878zk_flat (p878zl_baseEdge β)<δ →
      p878zl_paramDist (fun _=>1) (fun _=>1) p878zk_flat b p878zk_flat (p878zl_baseEdge β)<ε) := by
  intro h
  obtain ⟨δ,hδ,hh⟩ := h (A-β) (by linarith)
  have ht := Metric.tendsto_nhds.mp (originality02_edge_escape A β R hA hβ hβA.le hR) δ hδ
  obtain ⟨m,hm⟩ := eventually_atTop.1 ht
  have he := hm m le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (p878zl_data_nonneg R hR _ _ _ _)] at he
  have hlt := hh _ (p878zl_edge_admissible A β hA hβA.le m) he
  have hw : p878zl_weights 1 (fun _=>1) (fun _=>1) := by simp [p878zl_weights]
  have hl := (p878zl_edge_modulus_lower A β R 1 hA hβ hβA.le hR _ _ hw m).2
  simp only [one_mul] at hl
  linarith

theorem originality02_no_edge_fact_holder (A β R p H α : ℝ)
    (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β < A) (hR : 0 < R)
    (hp : 0 ≤ p) (hH : 0 ≤ H) (hα : p/2 < α) :
    ¬ originality02_edgeModulus A β R (p878zm_fact p) (fun t => H*(max 0 t)^α) := by
  intro h
  have ha : 0 < α := by linarith
  let s : ℝ := 2*α-p
  have hs : 0 < s := by dsimp [s]; linarith
  let x : ℝ := (24*A*R)^2
  let L : ℝ := (2*A*(1+A))*p878zm_expSum (24*A*R)
  let y : ℝ := (x^α)^(s⁻¹)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hL : 0 ≤ L := mul_nonneg (by positivity) (p878zm_expSum_nonneg _ (by positivity))
  have hys : y^s = x^α := Real.rpow_inv_rpow (by positivity) hs.ne'
  have hz (m : ℕ) (hm : 1 ≤ m) : A-β ≤ (H*L^α)*(y^m/(m.factorial:ℝ))^s := by
    have hf : 0 < (m.factorial:ℝ) := by positivity
    have hb : 0 ≤ p878zm_tailBound A R m := by
      unfold p878zm_tailBound
      exact mul_nonneg hL (by positivity)
    have ht := originality02_edge_lower A β R 1 hA hβ hβA.le hR.le _ (p878zm_fact_weights p hp) _ h m
    rw [max_eq_right hb] at ht
    have hh := ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb (p878zm_fact_tail A R hA hR.le m) ha.le) hH)
    change 1/(m.factorial:ℝ)^p*(A-β) ≤ H*(L*(x^m/(m.factorial:ℝ)^2))^α at hh
    rw [Real.mul_rpow hL (by positivity), Real.div_rpow (by positivity) (by positivity),
      p878zm_pow_rpow x hx m α, p878zm_pow_rpow _ hf.le 2 α] at hh
    have he : (((m.factorial:ℝ)^α)^2) = (m.factorial:ℝ)^(2*α) := by
      rw [pow_two, ← Real.rpow_add hf]; congr 1; ring
    rw [he] at hh
    rw [Real.div_rpow (by positivity) hf.le, p878zm_pow_rpow y hy m s, hys, Real.rpow_sub hf]
    have hfp : 0 < (m.factorial:ℝ)^p := by positivity
    have hfa : 0 < (m.factorial:ℝ)^(2*α) := by positivity
    have h' := mul_le_mul_of_nonneg_right hh hfp.le
    have he' : (1/(m.factorial:ℝ)^p*(A-β))*(m.factorial:ℝ)^p = A-β := by field_simp
    rw [he'] at h'
    apply h'.trans_eq
    dsimp only [s]
    field_simp
    <;> ring
  have ht := (Real.summable_pow_div_factorial y).tendsto_atTop_zero
  have hc := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.comp ht
  rw [Real.zero_rpow hs.ne'] at hc
  have hd := hc.const_mul (H*L^α)
  rw [mul_zero] at hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hd ((A-β)/2) (by linarith))
  have ht' := hN (N+1) (by omega)
  rw [Real.dist_eq,sub_zero] at ht'
  change |(H*L^α)*(y^(N+1)/((N+1).factorial:ℝ))^s| < (A-β)/2 at ht'
  linarith [hz (N+1) (by omega),le_abs_self ((H*L^α)*(y^(N+1)/((N+1).factorial:ℝ))^s)]


end
end Lanzarini
