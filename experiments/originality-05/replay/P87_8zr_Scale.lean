import P87_8zr_Critical
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology

theorem p878zr_jacobi_scale {N : ℕ} (a b : Fin N → ℝ) (s : ℝ) (i j : Fin N) :
    p878zr_jacobi (fun k => s*a k) (fun k => s*b k) i j = (s:ℂ)*p878zr_jacobi a b i j := by
  unfold p878zr_jacobi
  split <;> try simp
  split <;> try simp
  split <;> simp

theorem p878zr_power_scale {N : ℕ} (a b : Fin N → ℝ) (s : ℝ) (k : ℕ) (i j : Fin N) :
    ((p878zr_jacobi (fun l => s*a l) (fun l => s*b l))^k) i j =
      (s:ℂ)^k*((p878zr_jacobi a b)^k) i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (p878zr_jacobi (fun l => s*a l) (fun l => s*b l)), pow_succ' (p878zr_jacobi a b),Matrix.mul_apply,Matrix.mul_apply,pow_succ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [p878zr_jacobi_scale,ih]
    ring

theorem p878zr_K_scale {N : ℕ} (a b : Fin N → ℝ) (s : ℝ) (z : Fin N) (r : ℕ) :
    p878zr_Kcoeff N (fun i => s*a i) (fun i => s*b i) z r =
      s^r*p878zr_Kcoeff N a b z r := by
  unfold p878zr_Kcoeff p878zr_U
  -- work at the complex sum before taking the real part
  have he :
      (∑ k ∈ Finset.range (r+1), ∑ i : Fin N,
        (i.val:ℂ)*p878zr_phase k (r-k)*
           (star (((p878zr_jacobi (fun l => s*a l) (fun l => s*b l))^k) i z) *
             (((p878zr_jacobi (fun l => s*a l) (fun l => s*b l))^(r-k)) i z))) =
      (s:ℂ)^r*(∑ k ∈ Finset.range (r+1), ∑ i : Fin N,
        (i.val:ℂ)*p878zr_phase k (r-k)*
          (star (((p878zr_jacobi a b)^k) i z)*(((p878zr_jacobi a b)^(r-k)) i z))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [p878zr_power_scale,p878zr_power_scale,star_mul,star_pow]
    simp only [Complex.star_def,Complex.conj_ofReal]
    have hkr : k+(r-k)=r := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have hpow : (s:ℂ)^r=(s:ℂ)^k*(s:ℂ)^(r-k) := by rw [←pow_add,hkr]
    rw [hpow]
    ring
  rw [he]
  simp [Complex.mul_re,←Complex.ofReal_pow]

end
end Lanzarini
