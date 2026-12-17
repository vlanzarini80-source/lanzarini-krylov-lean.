import P87_8zd_Leading
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

def p878zd_K (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) : ℝ :=
  krylovComplexityAt N a b t (fun j => if j=z then 1 else 0)

theorem p878zd_K_series (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (t : ℝ) :
    HasSum (fun r : ℕ => p878zd_Kcoeff N a b z r*t^r) (p878zd_K N a b z t) := by
  let ψ := jacobiState N a b t (fun j => if j=z then 1 else 0)
  have he : ((p878zd_K N a b z t):ℂ) = ∑ i : Fin N, (i.val:ℂ)*(star (ψ i)*ψ i) := by
    unfold p878zd_K krylovComplexityAt krylovComplexity
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
    simp [ψ,Complex.star_def]
  have h := hasSum_sum (s:=Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    (p878zb_product N a b i i z t).mul_left (i.val:ℂ))
  change HasSum _ (∑ i : Fin N, (i.val:ℂ)*(star (ψ i)*ψ i)) at h
  rw [←he] at h
  have hreal := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply,Complex.ofReal_re] at hreal
  apply hreal.congr_fun
  intro r
  simp only [p878zd_Kcoeff,p878zd_U,p878zb_phase]
  have hh (x : ℂ) : x.re * t^r = (x*(t:ℂ)^r).re := by
    rw [←Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hh]
  apply congrArg Complex.re
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.range (r+1))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k hk
  have hp : (t:ℂ)^r = (t:ℂ)^k*(t:ℂ)^(r-k) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  simp only [p878zb_amp,star_mul,star_pow,Complex.star_def,Complex.conj_ofReal,hp]
  ring

theorem p878zd_K_deriv (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    p878zd_Kcoeff N a b z r = iteratedDeriv r (p878zd_K N a b z) 0 / (r.factorial:ℝ) :=
  p878zb_series_deriv _ _ (p878zd_K_series N a b z) r

theorem p878zd_K_physical_leading (a c b d : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i)
    (z u : Fin N) (hz : z.val=0) (hu : u.val=m) :
    (iteratedDeriv (2*m) (p878zd_K N a b z) 0 - iteratedDeriv (2*m) (p878zd_K N c d z) 0)/((2*m).factorial:ℝ) =
    (m:ℝ)*((p878zb_B b m)^2-(p878zb_B d m)^2)/((2*(m:ℝ)-1)*(m.factorial:ℝ)^2) := by
  rw [sub_div,←p878zd_K_deriv,←p878zd_K_deriv]
  exact p878zd_K_leading_prod a c b d m hm ha hb z u hz hu

#print axioms p878zd_K_series
#print axioms p878zd_K_deriv
#print axioms p878zd_K_physical_leading
end
end Lanzarini
