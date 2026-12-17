import P87_8zd_Identification
import P87_8zd_GaugeBridge
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

theorem p878zd_K_edge_formula (a c b d : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m) (hmN : m<N)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i)
    (z : Fin N) (hz : z.val=0) :
    (iteratedDeriv (2*m) (p878zd_K N a b z) 0 - iteratedDeriv (2*m) (p878zd_K N c d z) 0)/((2*m).factorial:ℝ) =
    (m:ℝ)*(p878zb_B b (m-1))^2*(b ⟨m-1,by omega⟩^2-d ⟨m-1,by omega⟩^2)/((2*(m:ℝ)-1)*(m.factorial:ℝ)^2) := by
  rw [p878zd_K_physical_leading a c b d m hm ha hb z ⟨m,hmN⟩ hz rfl]
  have h1 := p878zd_B_succ b (m-1) (by omega)
  have h2 := p878zd_B_succ d (m-1) (by omega)
  rw [show m-1+1=m by omega] at h1 h2
  have hprev := p878zd_B_congr b d (m-1) (by intro i hi; exact hb i (by omega))
  rw [h1,h2,←hprev]
  ring

-- All lower Taylor derivatives of K agree under the depth-m prefix hypothesis.
theorem p878zd_K_deriv_below (a c b d : Fin N → ℝ) (m r : ℕ)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i)
    (z : Fin N) (hz : z.val=0) (hr : r<2*m) :
    iteratedDeriv r (p878zd_K N a b z) 0 = iteratedDeriv r (p878zd_K N c d z) 0 := by
  have h := p878zd_K_below a c b d m r ha hb z hz hr
  rw [p878zd_K_deriv,p878zd_K_deriv] at h
  exact (div_left_inj' (show (r.factorial:ℝ) ≠ 0 by positivity)).mp h

-- Trial-edge reconstruction: agreement before the new edge and zero
-- at the trial edge. No condition on the unknown higher entries.
theorem p878zd_recover_edge (a c b d : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m) (hmN : m<N)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i)
    (hbp : ∀ i, i.val+1 < N → 0 < b i) (hd : d ⟨m-1,by omega⟩=0)
    (z : Fin N) (hz : z.val=0) :
    b ⟨m-1,by omega⟩^2 =
      ((iteratedDeriv (2*m) (p878zd_K N a b z) 0 - iteratedDeriv (2*m) (p878zd_K N c d z) 0)/((2*m).factorial:ℝ)) *
      ((2*(m:ℝ)-1)*(m.factorial:ℝ)^2)/((m:ℝ)*(p878zb_B b (m-1))^2) := by
  rw [p878zd_K_edge_formula a c b d m hm hmN ha hb z hz,hd]
  have hmp : (m:ℝ) ≠ 0 := by exact_mod_cast (show m≠0 by omega)
  have hp := p878zd_B_pos b (m-1) (by omega) hbp
  have hpos : (2*(m:ℝ)-1) ≠ 0 := by
    have hl : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  field_simp [hmp,ne_of_gt hp,hpos]
  ring_nf
  field_simp [show -(1:ℝ)+(m:ℝ)*2 ≠ 0 by intro h; apply hpos; linarith]
  <;> ring

-- Trial diagonal reconstruction after the connecting edge has been recovered.
theorem p878zd_recover_diagonal (a c b d : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m) (hmN : m<N)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val < m → b i=d i)
    (hbp : ∀ i, i.val+1 < N → 0 < b i) (hc : c ⟨m,hmN⟩=0)
    (z : Fin N) (hz : z.val=0) :
    a ⟨m,hmN⟩ =
      -2*(2*(m:ℝ)-1)*(m.factorial:ℝ)^2 *
        ((iteratedDeriv (2*m) (p878zb_Q N a b z) 0 - iteratedDeriv (2*m) (p878zb_Q N c d z) 0)/((2*m).factorial:ℝ)) /
          (p878zb_B b m)^2 := by
  rw [p878zd_Q_local_leading a c b d m hm ha hb z ⟨m,hmN⟩ hz rfl,hc]
  have hp := p878zd_B_pos b m hmN hbp
  have hpos : (2*(m:ℝ)-1) ≠ 0 := by
    have hl : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  field_simp [ne_of_gt hp,hpos]
  <;> ring

-- Observables in the original (arbitrary) gauge: K and Qraw+a_0 K.
-- Identification uses only the even derivatives at orders 2...2(N-1).
theorem p878zd_physical_identification (a c b d : Fin N → ℝ) (z : Fin N) (hz : z.val=0)
    (hbp : ∀ i, i.val+1 < N → 0 < b i) (hdp : ∀ i, i.val+1 < N → 0 < d i)
    (hK : ∀ m, 1 ≤ m → m<N → iteratedDeriv (2*m) (p878zd_K N a b z) 0 = iteratedDeriv (2*m) (p878zd_K N c d z) 0)
    (hQ : ∀ m, 1 ≤ m → m<N → iteratedDeriv (2*m) (fun t => p878zb_Q N a b z t+a z*p878zd_K N a b z t) 0 =
      iteratedDeriv (2*m) (fun t => p878zb_Q N c d z t+c z*p878zd_K N c d z t) 0) :
    (∀ i, a i-c i=a z-c z) ∧ (∀ i, i.val+1 < N → b i=d i) := by
  apply p878zd_centered_identification a c b d z hz hbp hdp
  · intro m hm hmN
    have ha := p878zd_K_gauge a b z (-a z)
    have hc := p878zd_K_gauge c d z (-c z)
    rw [show (fun i => a i-a z) = (fun i => a i+(-a z)) by rfl,ha,
      show (fun i => c i-c z) = (fun i => c i+(-c z)) by rfl,hc]
    exact hK m hm hmN
  · intro m hm hmN
    rw [p878zd_Q_center,p878zd_Q_center]
    exact hQ m hm hmN

#print axioms p878zd_K_edge_formula
#print axioms p878zd_K_deriv_below
#print axioms p878zd_recover_edge
#print axioms p878zd_recover_diagonal
#print axioms p878zd_physical_identification
end
end Lanzarini
