import P87_8z_TerminalTwoSite
import P87_8z_PhysicalDefectAmplitude
import P87_8z_CriticalNormPhysicalCoefficient
import P87_8z_ScalarFixedBridge
import P87_FinitePhysicalBridge
import P86_3i4_Equation8

open Filter Asymptotics
open scoped BigOperators Topology
namespace Lanzarini
noncomputable section

-- Prop. 3.1 Eq. (6), including N=2 and N=3: original residual and physical quotient.
theorem p878z_prop31_eq6 (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val=0) (hN : 2≤N) (hb : b z≠0) :
    ((fun t : ℝ => p86_91_D N a b z t - (a ⟨1,by omega⟩-a z)^2/4*t^2)
      =O[𝓝[≠] 0] (fun t : ℝ => t^4)) ∧
    ((fun t : ℝ => p87_physical_D N a b z t - (a ⟨1,by omega⟩-a z)^2/4*t^2)
      =O[𝓝[≠] 0] (fun t : ℝ => t^4)) := by
  have h := p878z_low_order2_assembly p86_91_D
    (by intro N a b z hz hN hb; exact p87_physical_bridge N a b z hz hN hb)
    p91_eq6 N a b z hz hN hb
  refine ⟨h,h.congr' ?_ Filter.EventuallyEq.rfl⟩
  filter_upwards [(p87_physical_bridge N a b z hz hN hb).symm] with t ht
  rw [ht]

-- Prop. 3.1 Eq. (7), including N=3 (site 2 must exist).
theorem p878z_prop31_eq7 (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val=0) (hN : 3≤N) (hb : b z≠0) (ha : a ⟨1,by omega⟩=a z) :
    ((fun t : ℝ => p86_91_D N a b z t - b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2/36*t^4)
      =O[𝓝[≠] 0] (fun t : ℝ => t^6)) ∧
    ((fun t : ℝ => p87_physical_D N a b z t - b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2/36*t^4)
      =O[𝓝[≠] 0] (fun t : ℝ => t^6)) := by
  have h := p878z_low_order4_assembly p86_91_D
    (by intro N a b z hz hN hb; exact p87_physical_bridge N a b z hz (by omega) hb)
    p91_eq7 N a b z hz hN hb ha
  refine ⟨h,h.congr' ?_ Filter.EventuallyEq.rfl⟩
  filter_upwards [(p87_physical_bridge N a b z hz (by omega) hb).symm] with t ht
  rw [ht]

-- The a_2 coefficient is undefined for N=2; the terminal boundary gives zero.
theorem p878z_prop31_two_site_terminal (a b : Fin 2 → ℝ) (z : Fin 2)
    (hz : z.val=0) (hb : b z≠0) (ha : a ⟨1,by decide⟩=a z) :
    (p86_91_D 2 a b z =O[𝓝[≠] 0] (fun t : ℝ => t^6)) ∧
    (p87_physical_D 2 a b z =O[𝓝[≠] 0] (fun t : ℝ => t^6)) := by
  have h := p878z_two_site_terminal_assembly p86_91_D
    (by intro N a b z hz hN hb; exact p87_physical_bridge N a b z hz hN hb)
    p91_eq7 a b z hz hb ha
  exact ⟨h,h.congr' (p87_physical_bridge 2 a b z hz (by decide) hb).symm Filter.EventuallyEq.rfl⟩

-- Lemma 4.1, modulus formulation, with the original stronger remainder.
theorem p878z_lemma41_modulus (N : ℕ) (b : Fin N → ℝ) (i j : Fin N)
    (r : ℕ) (hi : i.val=1) (hj : j.val=r+2)
    (h : ∀ l < r, p86_3i2_omega N b l = 0)
    (hb : ∀ l : Fin N, l.val+1<N → 0<b l) :
    (fun t : ℝ => ‖p86_3i2_wedge N b i j 0 t‖ -
      (2*p86_3c_edge N b 0*p86_3c_B (p86_3c_edge N b) (r+2)*
        |p86_3i2_omega N b r| / ((r+4).factorial:ℝ))*|t|^(r+4))
        =O[𝓝 0] (fun t : ℝ => t^(r+6)) := by
  have he (l : ℕ) : 0 ≤ p86_3c_edge N b l := by
    by_cases hl : l+1<N
    · simpa [p86_3c_edge,hl] using (hb ⟨l,by omega⟩ hl).le
    · simp [p86_3c_edge,hl]
  have hB : 0 ≤ p86_3c_B (p86_3c_edge N b) (r+2) := by
    unfold p86_3c_B
    exact Finset.prod_nonneg (fun l _ => he l)
  exact p878z_critical_modulus_expansion _ r _ _ _ (he 0) hB
    (p86_3i4_equation8 N b i j r hi hj h)

-- Lemma 5.1, actual amplitude when only the specified diagonal is varied.
theorem p878z_lemma51_amplitude (N : ℕ) (a c b : Fin N → ℝ) (n : ℕ)
    (ha : ∀ j : Fin N, j.val≠n → a j=c j) (z i : Fin N) (hz : z.val=0) :
    (fun t : ℝ => jacobiState N a b t (p86_G_e0 z) i -
      jacobiState N c b t (p86_G_e0 z) i)
      =O[𝓝 0] (fun t : ℝ => t^(n+1+(n-i.val)+(i.val-n))) := by
  exact p878z_physical_single_defect_amplitude N a c b n ha z i hz

-- Lemma 7.1: fixed first actual diagonal defect, NOT a uniform-in-defect family.
theorem p878z_lemma71_scalar (N : ℕ) (a b : Fin N → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (ha : ∀ j : Fin N, j.val < m → a j=0)
    (z i : Fin N) (hz : z.val=0) (hi : i.val=m) (hd : a i≠0) :
    let Q : ℝ → ℝ := fun t => (jacobiInner
      (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
      (fun l => -Complex.I * p76_centeredEnergy N a b
        (jacobiState N a b t (p86_G_e0 z)) l)).im
    (Q =O[𝓝 0] (fun t : ℝ => a i*t^(2*m))) ∧
    ((fun t : ℝ => (Q t)^2) =O[𝓝 0] (fun t : ℝ => t^(4*m))) ∧
    ((fun t : ℝ => (Q t)^2) =o[𝓝 0] (fun t : ℝ => t^(2*m+2))) := by
  dsimp only
  have hs : (fun t : ℝ => ((jacobiInner
      (krylovCenteredState (jacobiState N a b t (p86_G_e0 z)))
      (fun l => -Complex.I * p76_centeredEnergy N a b
        (jacobiState N a b t (p86_G_e0 z)) l)).im)^2) =O[𝓝 0] (fun t : ℝ => t^(4*m)) := by
    simpa only [p86_S_inner_bridge N a b z (ha z (by omega))] using
      p86_R_scalar_square N a b m hm ha z hz
  exact ⟨p878z_scalar_fixed_real _ (a i) hd m (p86_S_physical_scalar_bound N a b m hm ha z hz),
    hs,p878z_scalar_square_subleading _ m hm hs⟩

#print axioms p878z_prop31_eq6
#print axioms p878z_prop31_eq7
#print axioms p878z_prop31_two_site_terminal
#print axioms p878z_lemma41_modulus
#print axioms p878z_lemma51_amplitude
#print axioms p878z_lemma71_scalar
end
end Lanzarini
