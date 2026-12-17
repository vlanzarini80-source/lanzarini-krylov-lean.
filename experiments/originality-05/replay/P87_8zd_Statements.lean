import P87_8zd_Final
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

def p878zd_Qcenter (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) : ℝ :=
  p878zb_Q N a b z t+a z*p878zd_K N a b z t

-- Final statements in the convention of P878zc: independent energy origins
-- and genuine physical derivatives, not a formal-series-only result.
theorem p878zd_K_centered_edge_formula (a c b d : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m) (hmN : m<N)
    (z : Fin N) (hz : z.val=0) (ha : ∀ i, i.val < m → a i-a z=c i-c z)
    (hb : ∀ i, i.val+1 < m → b i=d i) :
    (iteratedDeriv (2*m) (p878zd_K N a b z) 0 - iteratedDeriv (2*m) (p878zd_K N c d z) 0)/((2*m).factorial:ℝ) =
    (m:ℝ)*(p878zb_B b (m-1))^2*(b ⟨m-1,by omega⟩^2-d ⟨m-1,by omega⟩^2)/((2*(m:ℝ)-1)*(m.factorial:ℝ)^2) := by
  have h := p878zd_K_edge_formula (fun i => a i-a z) (fun i => c i-c z) b d m hm hmN ha hb z hz
  have h1 := p878zd_K_gauge a b z (-a z)
  have h2 := p878zd_K_gauge c d z (-c z)
  simpa only [sub_eq_add_neg,h1,h2] using h

theorem p878zd_K_centered_below (a c b d : Fin N → ℝ) (m r : ℕ)
    (z : Fin N) (hz : z.val=0) (ha : ∀ i, i.val < m → a i-a z=c i-c z)
    (hb : ∀ i, i.val+1 < m → b i=d i) (hr : r<2*m) :
    iteratedDeriv r (p878zd_K N a b z) 0 = iteratedDeriv r (p878zd_K N c d z) 0 := by
  have h := p878zd_K_deriv_below (fun i => a i-a z) (fun i => c i-c z) b d m r ha hb z hz hr
  have h1 := p878zd_K_gauge a b z (-a z)
  have h2 := p878zd_K_gauge c d z (-c z)
  simpa only [sub_eq_add_neg,h1,h2] using h

theorem p878zd_Q_centered_leading (a c b d : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (z u : Fin N) (hz : z.val=0) (hu : u.val=m)
    (ha : ∀ i, i.val < m → a i-a z=c i-c z) (hb : ∀ i, i.val < m → b i=d i) :
    (iteratedDeriv (2*m) (p878zd_Qcenter N a b z) 0 - iteratedDeriv (2*m) (p878zd_Qcenter N c d z) 0)/((2*m).factorial:ℝ) =
    -(((a u-a z)-(c u-c z))*(p878zb_B b m)^2)/(2*(2*(m:ℝ)-1)*(m.factorial:ℝ)^2) := by
  have h := p878zd_Q_local_leading (fun i => a i-a z) (fun i => c i-c z) b d m hm ha hb z u hz hu
  rw [p878zd_Q_center,p878zd_Q_center] at h
  exact h

theorem p878zd_Q_centered_below (a c b d : Fin N → ℝ) (m r : ℕ)
    (z : Fin N) (hz : z.val=0) (ha : ∀ i, i.val < m → a i-a z=c i-c z)
    (hb : ∀ i, i.val < m → b i=d i) (hr : r<2*m) :
    iteratedDeriv r (p878zd_Qcenter N a b z) 0 = iteratedDeriv r (p878zd_Qcenter N c d z) 0 := by
  let A : Fin N → ℝ := fun i => a i-a z
  let C : Fin N → ℝ := fun i => c i-c z
  have h1 := p878za_physical_scalar_coefficient_tail N A C b m r ha z hz hr
  have h2 := p878zd_Q_edge_local C b d m r hb z hz hr.le
  rw [h2] at h1
  rw [p878zb_Q_deriv,p878zb_Q_deriv] at h1
  have h := (div_left_inj' (show (r.factorial:ℝ) ≠ 0 by positivity)).mp h1
  change iteratedDeriv r (p878zb_Q N (fun i => a i-a z) b z) 0 =
    iteratedDeriv r (p878zb_Q N (fun i => c i-c z) d z) 0 at h
  rw [p878zd_Q_center,p878zd_Q_center] at h
  exact h

#print axioms p878zd_K_centered_edge_formula
#print axioms p878zd_K_centered_below
#print axioms p878zd_Q_centered_leading
#print axioms p878zd_Q_centered_below
end
end Lanzarini
