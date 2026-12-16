import P87_8_TheoremBridge
open Filter Asymptotics
open scoped Topology BigOperators Matrix.Norms.Operator
namespace Lanzarini
noncomputable section

-- The finite API uses outgoing edges, the infinite API incoming edges.
def p878_finA (M : ℕ) (a : ℕ → ℝ) : Fin M → ℝ := fun i => a i.val
def p878_finB (M : ℕ) (b : ℕ → ℝ) : Fin M → ℝ := fun i => b (i.val+1)

theorem p878_cut_matrix_step (M : ℕ) (a b : ℕ → ℝ) (x : ℕ → ℂ)
    (i : Fin M) :
    p871_step a (p877_cut_b M b) x i.val =
      (jacobiComplex M (p878_finA M a) (p878_finB M b)).mulVec
        (fun j => x j.val) i := by
  classical
  let A := jacobiComplex M (p878_finA M a) (p878_finB M b)
  have he (j : Fin M) : A i j * x j.val =
      (if j = i then (a i.val : ℂ)*x i.val else 0) +
      (if j.val = i.val+1 then (b (i.val+1) : ℂ)*x (i.val+1) else 0) +
      (if j.val+1 = i.val then (b i.val : ℂ)*x (i.val-1) else 0) := by
    by_cases h : j = i
    · subst j; simp [A,jacobiComplex,jacobiReal,jacobiRealEntry,p878_finA,p878_finB]
    · have h' : i ≠ j := Ne.symm h
      by_cases h1 : j.val = i.val+1
      · have h2 : j.val+1 ≠ i.val := by omega
        have h3 : i.val+1+1 ≠ i.val := by omega
        simp [A,jacobiComplex,jacobiReal,jacobiRealEntry,p878_finA,p878_finB,h,h',h1,h2,h3,show i.val+1 ≠ i.val by omega]
      · by_cases h2 : j.val+1 = i.val
        · have hv : j.val = i.val-1 := by omega
          have h1' : i.val+1 ≠ j.val := Ne.symm h1
          have hv1 : i.val-1+1 = i.val := by omega
          have hv2 : i.val+1 ≠ i.val-1 := by omega
          simp [A,jacobiComplex,jacobiReal,jacobiRealEntry,p878_finA,p878_finB,h,h',h1,h1',h2,hv,hv1,hv2]
        · have h1' : i.val+1 ≠ j.val := Ne.symm h1
          simp [A,jacobiComplex,jacobiReal,jacobiRealEntry,p878_finA,p878_finB,h,h',h1,h1',h2]
  change _ = ∑ j : Fin M, A i j * x j.val
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have hdiag : (∑ j : Fin M, if j = i then (a i.val : ℂ)*x i.val else 0) = (a i.val : ℂ)*x i.val := by simp
  rw [hdiag]
  have hup : (∑ j : Fin M, if j.val = i.val+1 then (b (i.val+1) : ℂ)*x (i.val+1) else 0) =
      (p877_cut_b M b (i.val+1) : ℂ)*x (i.val+1) := by
    by_cases hi : i.val+1 < M
    · let j : Fin M := ⟨i.val+1,hi⟩
      rw [Finset.sum_eq_single j]
      · simp [j,p877_cut_b,hi]
      · intro l hl hne
        have hh : l.val ≠ i.val+1 := fun h => hne (Fin.ext h)
        simp [hh]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [p877_cut_b,hi]
      · intro j hj
        have hh : j.val ≠ i.val+1 := by omega
        simp [hh]
  have hdown : (∑ j : Fin M, if j.val+1 = i.val then (b i.val : ℂ)*x (i.val-1) else 0) =
      (if i.val = 0 then 0 else (p877_cut_b M b i.val : ℂ)*x (i.val-1)) := by
    by_cases hi : i.val = 0
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro j hj; simp [hi]
    · let j : Fin M := ⟨i.val-1,by omega⟩
      rw [Finset.sum_eq_single j]
      · have hj : j.val+1 = i.val := by dsimp [j]; omega
        simp [hj,hi,p877_cut_b,i.isLt]
      · intro l hl hne
        have hh : l.val+1 ≠ i.val := by
          intro h; apply hne; apply Fin.ext; dsimp [j]; omega
        simp [hh]
      · simp
  rw [hup,hdown]
  rfl

theorem p878_cut_matrix_power (M : ℕ) (a b : ℕ → ℝ) (z : Fin M)
    (hz : z.val = 0) (k : ℕ) (i : Fin M) :
    p871_power a (p877_cut_b M b) k i.val =
      (jacobiComplex M (p878_finA M a) (p878_finB M b)^k) i z := by
  induction k generalizing i with
  | zero =>
    have he : i.val = 0 ↔ i = z := ⟨fun h => Fin.ext (h.trans hz.symm),fun h => h ▸ hz⟩
    simp [p871_power,Matrix.one_apply,he]
  | succ k ih =>
    rw [p871_power,p878_cut_matrix_step,pow_succ',Matrix.mul_apply,Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ih j]

-- Continuous entry extraction permits a comparison of the two convergent series.
theorem p878_cut_matrix_state (M : ℕ) (a b : ℕ → ℝ) (z : Fin M)
    (hz : z.val = 0) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) (i : Fin M) :
    p873_series a (p877_cut_b M b) (t:ℂ) 0 i.val =
      jacobiState M (p878_finA M a) (p878_finB M b) t (p86_G_e0 z) i := by
  let G := jacobiEvolutionGenerator M (p878_finA M a) (p878_finB M b) t
  let L : Matrix (Fin M) (Fin M) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => X i z
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let LC := L.toContinuousLinearMap
  have hf := LC.hasSum (NormedSpace.expSeries_summable' (𝕂 := ℂ) G).hasSum
  have hs := (p875_eval i.val).hasSum
    (p871_analytic_series a (p877_cut_b M b) C hC ha (p877_cut_growth M b C hC hb) (t:ℂ) ht).hasSum
  have he (k : ℕ) : LC ((k.factorial⁻¹ : ℂ) • G^k) =
      p875_eval i.val (((-Complex.I*(t:ℂ))^k/(k.factorial:ℂ)) • p871_powerL2 a (p877_cut_b M b) k) := by
    change (((k.factorial⁻¹ : ℂ) • G^k) i z) =
      ((-Complex.I*(t:ℂ))^k/(k.factorial:ℂ))*p871_power a (p877_cut_b M b) k i.val
    rw [p878_cut_matrix_power M a b z hz]
    simp only [G,jacobiEvolutionGenerator,smul_pow,Matrix.smul_apply,smul_eq_mul]
    rw [show -(t:ℂ)*Complex.I = -Complex.I*(t:ℂ) by ring]
    ring
  simp_rw [he] at hf
  have hh := hs.unique hf
  change p873_series a (p877_cut_b M b) (t:ℂ) 0 i.val = LC (∑' k : ℕ, (k.factorial⁻¹ : ℂ) • G^k) at hh
  rw [← congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix (Fin M) (Fin M) ℂ)) G] at hh
  unfold jacobiState jacobiPropagator
  simp only [Matrix.mulVec,dotProduct,p86_G_e0,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact hh

theorem p878_cut_matrix_moment (M : ℕ) (a b : ℕ → ℝ) (z : Fin M)
    (hz : z.val = 0) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (t : ℝ) (ht : 3*C*‖(t:ℂ)‖ < 1) (j : ℕ) :
    p877_moment a (p877_cut_b M b) j t = ∑ i : Fin M, (i.val:ℝ)^j *
      Complex.normSq (jacobiState M (p878_finA M a) (p878_finB M b) t (p86_G_e0 z) i) := by
  rw [p877_cut_moment_finite M (by omega) a b C hC ha hb t ht]
  rw [← Fin.sum_univ_eq_sum_range (fun n : ℕ => (n:ℝ)^j * ‖p873_series a (p877_cut_b M b) (t:ℂ) 0 n‖^2) M]
  apply Finset.sum_congr rfl
  intro i hi
  rw [p878_cut_matrix_state M a b z hz C hC ha hb t ht i,Complex.sq_norm]

-- Equality holds on an open interval, so it also identifies the real derivative.
theorem p878_cut_matrix_deficit (M : ℕ) (hM : 1 < M) (a b : ℕ → ℝ)
    (z : Fin M) (hz : z.val = 0) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    p878_deficit a (p877_cut_b M b) =ᶠ[𝓝 0]
      p87_physical_D M (p878_finA M a) (p878_finB M b) z := by
  let A := p878_finA M a
  let B := p878_finB M b
  let K := fun t => krylovComplexityAt M A B t (p86_G_e0 z)
  let S := fun t => krylovSecondMomentAt M A B t (p86_G_e0 z)
  let I := {t : ℝ | 3*C*|t| < 1}
  have ho : IsOpen I := isOpen_lt (continuous_const.mul continuous_abs) continuous_const
  have hzero : (0:ℝ) ∈ I := by simp [I]
  have hK (t : ℝ) (ht : t ∈ I) : p877_moment a (p877_cut_b M b) 1 t = K t := by
    have ht' : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,I] using ht
    simpa [K,A,B,krylovComplexityAt,krylovComplexity] using p878_cut_matrix_moment M a b z hz C hC ha hb t ht' 1
  have hS (t : ℝ) (ht : t ∈ I) : p877_moment a (p877_cut_b M b) 2 t = S t := by
    have ht' : 3*C*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,I] using ht
    simpa [S,A,B,krylovSecondMomentAt,krylovSecondMoment] using p878_cut_matrix_moment M a b z hz C hC ha hb t ht' 2
  filter_upwards [ho.mem_nhds hzero] with t ht
  have he : p877_moment a (p877_cut_b M b) 1 =ᶠ[𝓝 t] K := by
    filter_upwards [ho.mem_nhds ht] with r hr
    exact hK r hr
  have hd := he.deriv_eq
  have hb1 : p877_cut_b M b 1 = B z := by simp [p877_cut_b,hM,B,p878_finB,hz]
  unfold p878_deficit p878_variance p87_physical_D
  change 1-(deriv (p877_moment a (p877_cut_b M b) 1) t)^2 /
    (4*(p877_cut_b M b 1)^2*(p877_moment a (p877_cut_b M b) 2 t-(p877_moment a (p877_cut_b M b) 1 t)^2)) =
    1-(deriv K t)^2/(4*(B z)^2*(S t-(K t)^2))
  rw [hd,hb1,hK t ht,hS t ht]

-- The paper has no incoming edge at the origin.
def p878_incoming (b : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else b n

def p878_omega (b : ℕ → ℝ) (r : ℕ) : ℝ :=
  p878_incoming b (r+3)^2 - 3*p878_incoming b (r+2)^2 +
  3*p878_incoming b (r+1)^2 - p878_incoming b r ^ 2

def p878_paperCoefficient (a b : ℕ → ℝ) (r : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (r+1), b (j+2)^2) / ((r+4).factorial : ℝ)^2 *
    (4*p878_omega b r^2 + b (r+3)^2*(a (r+3)-a 0)^2)

theorem p878_prefix_incoming (M : ℕ) (b : ℕ → ℝ) (n : ℕ) (hn : n < M) :
    p86_paper_b M (p878_finB M b) n = p878_incoming b n := by
  cases n with
  | zero => simp [p86_paper_b,p878_incoming]
  | succ n => simp [p86_paper_b,p86_3c_edge,p878_finB,p878_incoming,show n+1 < M by omega]

theorem p878_prefix_omega (M : ℕ) (b : ℕ → ℝ) (r : ℕ) (hr : r+3 < M) :
    p86_paper_omega M (p878_finB M b) r = p878_omega b r := by
  unfold p86_paper_omega p878_omega
  rw [p878_prefix_incoming M b (r+3) (by omega),p878_prefix_incoming M b (r+2) (by omega),
    p878_prefix_incoming M b (r+1) (by omega),p878_prefix_incoming M b r (by omega)]

theorem p878_prefix_coefficient (M : ℕ) (a b : ℕ → ℝ) (r : ℕ) (hr : r+3 < M)
    (z : Fin M) (hz : z.val = 0) :
    p86_paper_C M (p878_finA M a) (p878_finB M b) r z = p878_paperCoefficient a b r := by
  have hp : (∏ j ∈ Finset.range (r+1), p86_paper_b M (p878_finB M b) (j+2)^2) =
      ∏ j ∈ Finset.range (r+1), b (j+2)^2 := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [p878_prefix_incoming M b (j+2) (by omega)]
    simp [p878_incoming]
  unfold p86_paper_C p878_paperCoefficient
  rw [hp,p878_prefix_omega M b r hr,p878_prefix_incoming M b (r+3) hr]
  simp [p878_incoming,p86_paper_delta,hr,p878_finA,hz]

-- Work on the punctured neighbourhood, as in the actual finite theorem.
theorem p878_physical_prefix_error (M r : ℕ) (hM : r+5 ≤ M)
    (a b : ℕ → ℝ) (z : Fin M) (hz : z.val = 0) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hS : 0 < S) (hSR : S < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hb1 : b 1 ≠ 0) :
    (fun t => p878_deficit a b t - p87_physical_D M (p878_finA M a) (p878_finB M b) z t)
      =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8)) := by
  have ht := p878_deficit_transfer_bigO M (by omega) a b C R S hC hR hS hSR hCR ha hb hb1
  have hr := p878_bigO_order_reduce _ _ _ (p878_cutoff_order r M hM) ht
  have he := p878_cut_matrix_deficit M (by omega) a b z hz C hC ha hb
  apply (hr.mono nhdsWithin_le_nhds).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  rw [ht]

theorem p878_semi_theorem81 (M r : ℕ) (hM : r+5 ≤ M)
    (a b : ℕ → ℝ) (z : Fin M) (hz : z.val = 0) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hS : 0 < S) (hSR : S < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hp : ∀ n, 0 < b (n+1))
    (ha0 : ∀ j ≤ r+2, a j = a 0) (hw : ∀ l < r, p878_omega b l = 0) :
    (fun t => p878_deficit a b t - p878_paperCoefficient a b r*t^(2*r+6))
      =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8)) := by
  let A := p878_finA M a
  let B := p878_finB M b
  have hpos : ∀ j : ℕ, 1 ≤ j → j ≤ r+2 → 0 < p86_paper_b M B j := by
    intro j hj hjr
    rw [p878_prefix_incoming M b j (by omega)]
    simpa [p878_incoming,show j ≠ 0 by omega,show j-1+1 = j by omega] using hp (j-1)
  have hf := p86_theorem81_original M A B r z hz (by omega)
    (fun j hj => by simpa [A,p878_finA,hz] using ha0 j.val (by omega)) hpos
    (fun l hl => by rw [p878_prefix_omega M b l (by omega)]; exact hw l hl)
  change (fun t => p86_91_D M A B z t - p86_paper_C M A B r z*t^(2*r+6)) =O[𝓝[≠] 0] _ at hf
  rw [p878_prefix_coefficient M a b r (by omega) z hz] at hf
  have he := p87_physical_bridge M A B z hz (by omega) (by simpa [B,p878_finB,hz] using (hp 0).ne')
  have hF : (fun t => p87_physical_D M A B z t - p878_paperCoefficient a b r*t^(2*r+6)) =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8)) := by
    apply hf.congr' _ Filter.EventuallyEq.rfl
    filter_upwards [he] with t ht
    rw [ht]
  have hD := p878_physical_prefix_error M r hM a b z hz C R S hC hR hS hSR hCR ha hb (hp 0).ne'
  have hh := hD.add hF
  convert hh using 1
  funext t
  ring

theorem p878_semi_theorem91 (M r : ℕ) (hM : r+5 ≤ M)
    (a b : ℕ → ℝ) (z : Fin M) (hz : z.val = 0) (C R S : ℝ)
    (hC : 0 < C) (hR : 0 < R) (hS : 0 < S) (hSR : S < R)
    (hCR : 3*C*‖(R:ℂ)‖ < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hp : ∀ n, 0 < b (n+1)) :
    (p878_deficit a b =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) ↔
      (∀ j ≤ r+3, a j = a 0) ∧ (∀ l ≤ r, p878_omega b l = 0) := by
  let A := p878_finA M a
  let B := p878_finB M b
  have hpos : ∀ j : ℕ, 1 ≤ j → j ≤ r+3 → 0 < p86_paper_b M B j := by
    intro j hj hjr
    rw [p878_prefix_incoming M b j (by omega)]
    simpa [p878_incoming,show j ≠ 0 by omega,show j-1+1 = j by omega] using hp (j-1)
  have hf := p87_physical_rigidity M A B r z hz (by omega) hpos
  have hD := p878_physical_prefix_error M r hM a b z hz C R S hC hR hS hSR hCR ha hb (hp 0).ne'
  constructor
  · intro h
    have hh := h.sub hD
    have hF : p87_physical_D M A B z =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8)) := by
      convert hh using 1
      funext t
      ring
    obtain ⟨hA,hW⟩ := hf.mp hF
    refine ⟨?_,?_⟩
    · intro j hj
      simpa [A,p878_finA,hz] using hA ⟨j,by omega⟩ hj
    · intro l hl
      simpa [B,p878_prefix_omega M b l (by omega : l+3 < M)] using hW l hl
  · rintro ⟨hA,hW⟩
    have hF := hf.mpr ⟨(fun j hj => by simpa [A,p878_finA,hz] using hA j.val hj),
      (fun l hl => by rw [p878_prefix_omega M b l (by omega)]; exact hW l hl)⟩
    have hh := hD.add hF
    convert hh using 1
    funext t
    ring

#print axioms p878_cut_matrix_step
#print axioms p878_cut_matrix_power
#print axioms p878_cut_matrix_state
#print axioms p878_cut_matrix_moment
#print axioms p878_cut_matrix_deficit
#print axioms p878_prefix_incoming
#print axioms p878_prefix_omega
#print axioms p878_prefix_coefficient
#print axioms p878_physical_prefix_error
#print axioms p878_semi_theorem81
#print axioms p878_semi_theorem91
end
end Lanzarini
