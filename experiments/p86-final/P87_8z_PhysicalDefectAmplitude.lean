import P87_8z_PhysicalPaddingCore
import P87_8y_DefectSummands

open Filter Asymptotics
open scoped BigOperators Topology Matrix.Norms.Operator
namespace Lanzarini
noncomputable section

-- General summable series: vanishing coefficients give a genuine time-domain bound.
theorem p878z_series_zero_remainder (c : ℕ → ℂ) (d : ℕ)
    (hs : Summable c) (hz : ∀ k < d, c k = 0) :
    (fun t : ℝ => ∑' k : ℕ, (t:ℂ)^k*c k) =O[𝓝 0] (fun t : ℝ => t^d) := by
  have hn := hs.norm
  apply IsBigO.of_bound (∑' k, ‖c k‖)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with t ht
  have ht1 : ‖t‖ ≤ 1 := by
    have h : |t|<1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    simpa [Real.norm_eq_abs] using h.le
  have hb (k : ℕ) : ‖(t:ℂ)^k*c k‖ ≤ ‖t‖^d * ‖c k‖ := by
    by_cases hk : k<d
    · simp [hz k hk]
    · rw [norm_mul,norm_pow,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) ht1 (by omega)) (norm_nonneg _)
  have hc : Summable fun k : ℕ => ‖(t:ℂ)^k*c k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hn.mul_left _)
  calc
    ‖∑' k : ℕ, (t:ℂ)^k*c k‖ ≤ ∑' k : ℕ, ‖(t:ℂ)^k*c k‖ := norm_tsum_le_tsum_norm hc
    _ ≤ ∑' k : ℕ, ‖t‖^d * ‖c k‖ := hc.tsum_le_tsum hb (hn.mul_left _)
    _ = (∑' k : ℕ, ‖c k‖) * ‖t^d‖ := by rw [tsum_mul_left,norm_pow,mul_comm]

def p878z_ampCoeff (N : ℕ) (a b : Fin N → ℝ) (i z : Fin N) (k : ℕ) : ℂ :=
  (k.factorial⁻¹ : ℂ) * (jacobiEvolutionGenerator N a b 1 ^ k) i z

theorem p878z_generator_scale_time (N : ℕ) (a b : Fin N → ℝ) (t : ℝ) :
    jacobiEvolutionGenerator N a b t = (t:ℂ) • jacobiEvolutionGenerator N a b 1 := by
  simp only [jacobiEvolutionGenerator,smul_smul,Complex.ofReal_one]
  rw [show -(1:ℂ)*Complex.I = -Complex.I by ring]
  congr 1
  ring

theorem p878z_amp_coeff_summable (N : ℕ) (a b : Fin N → ℝ) (i z : Fin N) (t : ℝ) :
    Summable (fun k : ℕ => (t:ℂ)^k * p878z_ampCoeff N a b i z k) := by
  let G := jacobiEvolutionGenerator N a b t
  let L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => X i z
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let LC := L.toContinuousLinearMap
  apply (LC.summable (NormedSpace.expSeries_summable' (𝕂 := ℂ) G)).congr
  intro k
  change (k.factorial⁻¹ : ℂ) * (G^k) i z = _
  rw [show G = (t:ℂ) • jacobiEvolutionGenerator N a b 1 from p878z_generator_scale_time N a b t,
    smul_pow]
  simp [p878z_ampCoeff,Matrix.smul_apply,smul_eq_mul]
  ring

theorem p878z_state_series (N : ℕ) (a b : Fin N → ℝ) (i z : Fin N) (t : ℝ) :
    jacobiState N a b t (fun j => if j=z then 1 else 0) i =
      ∑' k : ℕ, (t:ℂ)^k * p878z_ampCoeff N a b i z k := by
  simp only [jacobiState,jacobiPropagator,Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,p878z_exp_entry]
  congr 1
  funext k
  rw [p878z_generator_scale_time,smul_pow]
  simp [p878z_ampCoeff,Matrix.smul_apply,smul_eq_mul]
  ring

theorem p878z_generator_band (N : ℕ) (a b : Fin N → ℝ) (t : ℝ) (i j : Fin N)
    (h : i.val > j.val+1 ∨ j.val > i.val+1) :
    jacobiEvolutionGenerator N a b t i j = 0 := by
  have he : i≠j := by intro e; subst j; omega
  have h1 : i.val+1≠j.val := by omega
  have h2 : j.val+1≠i.val := by omega
  simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,he,h1,h2]

theorem p878z_generator_single_defect (N : ℕ) (a c b : Fin N → ℝ) (n : ℕ)
    (ha : ∀ j : Fin N, j.val ≠ n → a j=c j) (t : ℝ) (i j : Fin N)
    (h : i≠j ∨ i.val≠n) :
    jacobiEvolutionGenerator N a b t i j = jacobiEvolutionGenerator N c b t i j := by
  by_cases he : i=j
  · subst j
    have hn : i.val≠n := by simpa using h
    simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,ha i hn]
  · simp [jacobiEvolutionGenerator,jacobiComplex,jacobiReal,jacobiRealEntry,he]

theorem p878z_single_defect_coefficient (N : ℕ) (a c b : Fin N → ℝ) (n : ℕ)
    (ha : ∀ j : Fin N, j.val ≠ n → a j=c j) (z i : Fin N) (hz : z.val=0)
    (k : ℕ) (hk : k<n+1+(n-i.val)+(i.val-n)) :
    p878z_ampCoeff N a b i z k = p878z_ampCoeff N c b i z k := by
  unfold p878z_ampCoeff
  rw [p878y_matrix_power_single_defect_locality _ _
    (p878z_generator_band N a b 1) (p878z_generator_band N c b 1) n
    (p878z_generator_single_defect N a c b n ha 1) z i hz k hk]

-- Lemma 5.1: variation of a specified diagonal entry in the actual Jacobi amplitude.
theorem p878z_physical_single_defect_amplitude (N : ℕ) (a c b : Fin N → ℝ) (n : ℕ)
    (ha : ∀ j : Fin N, j.val ≠ n → a j=c j) (z i : Fin N) (hz : z.val=0) :
    (fun t : ℝ => jacobiState N a b t (fun j => if j=z then 1 else 0) i -
      jacobiState N c b t (fun j => if j=z then 1 else 0) i)
      =O[𝓝 0] (fun t : ℝ => t^(n+1+(n-i.val)+(i.val-n))) := by
  let D : ℕ → ℂ := fun k => p878z_ampCoeff N a b i z k - p878z_ampCoeff N c b i z k
  have ha1 : Summable (p878z_ampCoeff N a b i z) := by
    simpa using p878z_amp_coeff_summable N a b i z 1
  have hc1 : Summable (p878z_ampCoeff N c b i z) := by
    simpa using p878z_amp_coeff_summable N c b i z 1
  have hD : Summable D := ha1.sub hc1
  have hzero : ∀ k < n+1+(n-i.val)+(i.val-n), D k=0 := by
    intro k hk
    simp [D,p878z_single_defect_coefficient N a c b n ha z i hz k hk]
  have he : (fun t : ℝ => jacobiState N a b t (fun j => if j=z then 1 else 0) i -
      jacobiState N c b t (fun j => if j=z then 1 else 0) i) =
      fun t : ℝ => ∑' k : ℕ, (t:ℂ)^k*D k := by
    funext t
    rw [p878z_state_series,p878z_state_series,← (p878z_amp_coeff_summable N a b i z t).tsum_sub
      (p878z_amp_coeff_summable N c b i z t)]
    simp [D,mul_sub]
  rw [he]
  exact p878z_series_zero_remainder D _ hD hzero

#print axioms p878z_series_zero_remainder
#print axioms p878z_generator_scale_time
#print axioms p878z_amp_coeff_summable
#print axioms p878z_state_series
#print axioms p878z_generator_band
#print axioms p878z_generator_single_defect
#print axioms p878z_single_defect_coefficient
#print axioms p878z_physical_single_defect_amplitude
end
end Lanzarini
