import P87_8zr_Scale
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology

theorem p878zr_Q_scale {N : ℕ} (a b : Fin N → ℝ) (s : ℝ) (z : Fin N) (r : ℕ) :
    p878zr_Qcoeff N (fun i => s*a i) (fun i => s*b i) z r =
      s^(r+1)*p878zr_Qcoeff N a b z r := by
  unfold p878zr_Qcoeff
  have he :
    (∑ k ∈ Finset.range (r+1), ∑ i : Fin N, ∑ j : Fin N,
      (((i.val:ℂ)+(j.val:ℂ))/2*p878zr_phase k (r-k))*
      (star (((p878zr_jacobi (fun l => s*a l) (fun l => s*b l))^k) i z)*
        p878zr_jacobi (fun l => s*a l) (fun l => s*b l) i j *
        (((p878zr_jacobi (fun l => s*a l) (fun l => s*b l))^(r-k)) j z))) =
    (s:ℂ)^(r+1)*(∑ k ∈ Finset.range (r+1), ∑ i : Fin N, ∑ j : Fin N,
      (((i.val:ℂ)+(j.val:ℂ))/2*p878zr_phase k (r-k))*
      (star (((p878zr_jacobi a b)^k) i z)*p878zr_jacobi a b i j*
        (((p878zr_jacobi a b)^(r-k)) j z))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [p878zr_power_scale,p878zr_power_scale,p878zr_jacobi_scale,star_mul,star_pow]
    simp only [Complex.star_def,Complex.conj_ofReal]
    have hkr : k+(r-k)=r := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have hpow : (s:ℂ)^(r+1)=(s:ℂ)^k*(s:ℂ)^(r-k)*(s:ℂ) := by rw [←pow_add,hkr,pow_succ]
    rw [hpow]
    ring
  rw [he]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

-- Physical chain with constant beta edges and perturbation beta*t.
def p878zr_scaledTerm (β t R : ℝ) (m r : ℕ) : ℝ :=
  let z : Fin (r+2) := ⟨0,by omega⟩
  let a : Fin (r+2) → ℝ := fun i => β*(if i.val=m then t else 0)
  let c : Fin (r+2) → ℝ := fun _ => β*0
  let b : Fin (r+2) → ℝ := fun _ => β*1
  (|p878zr_Kcoeff (r+2) a b z r-p878zr_Kcoeff (r+2) c b z r|+
   |p878zr_Qcoeff (r+2) a b z r-p878zr_Qcoeff (r+2) c b z r|)*R^r

def p878zr_scaledDist (β t R : ℝ) (m : ℕ) : ℝ :=
  ∑' r : ℕ, p878zr_scaledTerm β t R m r

theorem p878zr_scaledTerm_bound (β t R : ℝ) (hβ : 0 < β) (hR : 0 ≤ R) (m r : ℕ) :
    p878zr_scaledTerm β t R m r ≤ max 1 β*p878zr_bumpTerm t (β*R) m r := by
  let A := max 1 β
  let z : Fin (r+2) := ⟨0,by omega⟩
  let a : Fin (r+2) → ℝ := fun i => if i.val=m then t else 0
  let c : Fin (r+2) → ℝ := fun _ => 0
  let b : Fin (r+2) → ℝ := fun _ => 1
  change (|p878zr_Kcoeff _ (fun i => β*a i) (fun i => β*b i) z r -
       p878zr_Kcoeff _ (fun i => β*c i) (fun i => β*b i) z r|+
      |p878zr_Qcoeff _ (fun i => β*a i) (fun i => β*b i) z r -
       p878zr_Qcoeff _ (fun i => β*c i) (fun i => β*b i) z r|)*R^r ≤
      A*((|p878zr_Kcoeff _ a b z r-p878zr_Kcoeff _ c b z r|+
      |p878zr_Qcoeff _ a b z r-p878zr_Qcoeff _ c b z r|)*(β*R)^r)
  rw [p878zr_K_scale,p878zr_K_scale,p878zr_Q_scale,p878zr_Q_scale,←mul_sub,←mul_sub,
      abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hβ.le _),abs_of_nonneg (pow_nonneg hβ.le _),pow_succ,
      show (β*R)^r=β^r*R^r by rw [mul_pow]]
  let K := |p878zr_Kcoeff _ a b z r-p878zr_Kcoeff _ c b z r|
  let Q := |p878zr_Qcoeff _ a b z r-p878zr_Qcoeff _ c b z r|
  have hK : 0 ≤ K := abs_nonneg _
  have hQ : 0 ≤ Q := abs_nonneg _
  change (β^r*K+β^r*β*Q)*R^r ≤ A*((K+Q)*(β^r*R^r))
  have hk := mul_le_mul_of_nonneg_right (show 1 ≤ A from le_max_left _ _) hK
  have hq := mul_le_mul_of_nonneg_right (show β ≤ A from le_max_right _ _) hQ
  calc
    _ = (K+β*Q)*(β^r*R^r) := by ring
    _ ≤ (A*K+A*Q)*(β^r*R^r) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ = _ := by ring

end
end Lanzarini
