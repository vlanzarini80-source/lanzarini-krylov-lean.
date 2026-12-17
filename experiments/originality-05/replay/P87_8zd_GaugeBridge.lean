import P87_8zd_Physical
import P87_8zd_GaugeImports
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

theorem p878zd_K_gauge (a b : Fin N → ℝ) (z : Fin N) (d : ℝ) :
    p878zd_K N (fun i => a i+d) b z = p878zd_K N a b z := by
  exact p86_gauge_complexity N a b d (fun j => if j=z then 1 else 0)

-- A raw scalar expectation changes by -d K under an energy shift.
-- This is the exact relation required to distinguish the manuscript's
-- centered scalar from the raw observable verified in P87.8zb.
theorem p878zd_Q_gauge (a b : Fin N → ℝ) (z : Fin N) (d t : ℝ) :
    p878zb_Q N (fun i => a i+d) b z t = p878zb_Q N a b z t - d*p878zd_K N a b z t := by
  let ψ := jacobiState N a b t (fun j => if j=z then 1 else 0)
  let φ := jacobiState N (fun i => a i+d) b t (fun j => if j=z then 1 else 0)
  let w := Complex.exp ((-(t:ℂ))*Complex.I*(d:ℂ))
  have hs (i : Fin N) : φ i = w*ψ i := by
    unfold φ ψ jacobiState
    rw [p86_gauge_propagator,Matrix.smul_mulVec]
    rfl
  have hn : Complex.normSq w=1 := by
    rw [←Complex.sq_norm,Complex.norm_exp]
    simp [w,Complex.mul_re,Complex.mul_im]
  have hw : star w*w=1 := by
    rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,hn]
    norm_num
  have hp (i j : Fin N) : star (φ i)*φ j=star (ψ i)*ψ j := by
    rw [hs,hs,star_mul]
    calc
      star (ψ i)*star w*(w*ψ j) = (star w*w)*(star (ψ i)*ψ j) := by ring
      _ = _ := by rw [hw,one_mul]
  have hK : ((p878zd_K N a b z t):ℂ) = ∑ i : Fin N, (i.val:ℂ)*(star (ψ i)*ψ i) := by
    unfold p878zd_K krylovComplexityAt krylovComplexity
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
    simp [ψ]
  have hD (i : Fin N) :
      (∑ j : Fin N, (((i.val:ℂ)+j.val)/2 * ((d:ℂ)*(1:Matrix (Fin N) (Fin N) ℂ) i j))*(star (ψ i)*ψ j)) =
        (d:ℂ)*((i.val:ℂ)*(star (ψ i)*ψ i)) := by
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply]; ring
    · intro j _ hj
      simp [Matrix.one_apply,Ne.symm hj]
    · simp
  unfold p878zb_Q
  change -(∑ i : Fin N, ∑ j : Fin N,
    (((i.val:ℂ)+j.val)/2 * jacobiComplex N (fun i => a i+d) b i j)*(star (φ i)*φ j)).re =
    -(∑ i : Fin N, ∑ j : Fin N, (((i.val:ℂ)+j.val)/2 * jacobiComplex N a b i j)*(star (ψ i)*ψ j)).re - d*p878zd_K N a b z t
  simp_rw [hp,p86_physical_matrix_shift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,add_mul,Finset.sum_add_distrib,hD]
  rw [←Finset.mul_sum,←hK]
  simp [Complex.add_re,Complex.mul_re]
  <;> ring

theorem p878zd_Q_center (a b : Fin N → ℝ) (z : Fin N) :
    p878zb_Q N (fun i => a i-a z) b z =
      fun t => p878zb_Q N a b z t + a z*p878zd_K N a b z t := by
  funext t
  have h := p878zd_Q_gauge a b z (-a z) t
  simpa [sub_eq_add_neg] using h

#print axioms p878zd_K_gauge
#print axioms p878zd_Q_gauge
#print axioms p878zd_Q_center
end
end Lanzarini
