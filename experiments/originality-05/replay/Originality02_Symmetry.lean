import P87_8zt_Gauge
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem originality02_jacobi_neg {N : ℕ} (a b : Fin N → ℝ) (i j : Fin N) :
    p878zr_jacobi (fun k => -a k) b i j =
      (-1:ℂ)^(1+i.val+j.val)*p878zr_jacobi a b i j := by
  by_cases he : i=j
  · subst j
    rw [show 1+i.val+i.val=2*i.val+1 by omega,pow_succ,p878zt_sign_even]
    simp [p878zr_jacobi]
  · by_cases h1 : i.val+1=j.val
    · rw [show 1+i.val+j.val=2*(i.val+1) by omega,p878zt_sign_even]
      simp [p878zr_jacobi,he,h1]
    · by_cases h2 : j.val+1=i.val
      · rw [show 1+i.val+j.val=2*(j.val+1) by omega,p878zt_sign_even]
        simp [p878zr_jacobi,he,h1,h2]
      · simp [p878zr_jacobi,he,h1,h2]

theorem originality02_power_neg {N : ℕ} (a b : Fin N → ℝ) (n : ℕ) (i j : Fin N) :
    ((p878zr_jacobi (fun k => -a k) b)^n) i j =
      (-1:ℂ)^(n+i.val+j.val)*((p878zr_jacobi a b)^n) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    by_cases h : i=j
    · subst j
      rw [show 0+i.val+i.val=2*i.val by omega,p878zt_sign_even]
      simp
    · simp [h]
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih,originality02_jacobi_neg]
    have hs : (-1:ℂ)^(n+i.val+k.val)*(-1:ℂ)^(1+k.val+j.val)=(-1:ℂ)^(n+1+i.val+j.val) := by
      rw [show 1+k.val+j.val=1+j.val+k.val by omega,p878zt_sign_add_cancel]
      congr 1
      omega
    rw [←hs]
    ring

theorem originality02_jacobi_real {N : ℕ} (a b : Fin N → ℝ) (i j : Fin N) :
    star (p878zr_jacobi a b i j) = p878zr_jacobi a b i j := by
  simp [p878zr_jacobi]

theorem originality02_power_real {N : ℕ} (a b : Fin N → ℝ) (n : ℕ) (i j : Fin N) :
    star (((p878zr_jacobi a b)^n) i j) = ((p878zr_jacobi a b)^n) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,star_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [star_mul,ih,originality02_jacobi_real]
    ring

-- Any real diagonal observable W, including every power of N.
def originality02_moment {N : ℕ} (W a b : Fin N → ℝ) (z : Fin N) (r : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (r+1), ∑ i : Fin N,
    (W i:ℂ)*p878zr_phase k (r-k)*p878zr_U (p878zr_jacobi a b) z i k (r-k)).re

theorem originality02_moment_reflect {N : ℕ} (W a b : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    originality02_moment W (fun i=> -a i) b z r =
      originality02_moment W a b z r := by
  unfold originality02_moment
  have he : (∑ k ∈ Finset.range (r+1), ∑ i : Fin N,
    (W i:ℂ)*p878zr_phase k (r-k)*p878zr_U (p878zr_jacobi (fun i=> -a i) b) z i k (r-k)) =
    star (∑ k ∈ Finset.range (r+1), ∑ i : Fin N,
    (W i:ℂ)*p878zr_phase k (r-k)*p878zr_U (p878zr_jacobi a b) z i k (r-k)) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold p878zr_U
    rw [originality02_power_neg,originality02_power_neg]
    simp only [star_mul,star_pow,star_neg,star_one,star_star,originality02_power_real,
      p878zt_phase_star,Complex.star_def,Complex.conj_ofReal]
    have hs : (-1:ℂ)^(k+i.val+z.val)*(-1:ℂ)^((r-k)+i.val+z.val) =
        (-1:ℂ)^(k+(r-k)) := by
      rw [show k+i.val+z.val=k+(i.val+z.val) by omega,
        show r-k+i.val+z.val=r-k+(i.val+z.val) by omega,p878zt_sign_add_cancel]
    -- regroup signs, then cancel even factors
    calc
      _ = ((-1:ℂ)^(k+i.val+z.val)*(-1:ℂ)^((r-k)+i.val+z.val)) *
          ((W i:ℂ)*p878zr_phase k (r-k)*((p878zr_jacobi a b)^k) i z*((p878zr_jacobi a b)^(r-k)) i z) := by ring
      _ = _ := by rw [hs]; ring
  rw [he]
  simp [Complex.star_def]


theorem originality02_Q_reflect {N : ℕ} (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    p878zr_Qcoeff N (fun i=> -a i) b z r = -p878zr_Qcoeff N a b z r := by
  unfold p878zr_Qcoeff
  have he : (∑ k ∈ Finset.range (r+1), ∑ i : Fin N, ∑ j : Fin N,
    (((i.val:ℂ)+(j.val:ℂ))/2 * p878zr_phase k (r-k)) *
      (star ((p878zr_jacobi (fun i=> -a i) b ^ k) i z) * p878zr_jacobi (fun i=> -a i) b i j *
        ((p878zr_jacobi (fun i=> -a i) b ^ (r-k)) j z))) =
    -star (∑ k ∈ Finset.range (r+1), ∑ i : Fin N, ∑ j : Fin N,
    (((i.val:ℂ)+(j.val:ℂ))/2 * p878zr_phase k (r-k)) *
      (star ((p878zr_jacobi a b ^ k) i z) * p878zr_jacobi a b i j *
        ((p878zr_jacobi a b ^ (r-k)) j z))) := by
    rw [star_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [star_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [originality02_power_neg,originality02_power_neg,originality02_jacobi_neg]
    simp only [star_mul,star_pow,star_neg,star_one,star_star,originality02_power_real,
      originality02_jacobi_real,p878zt_phase_star,star_div₀,star_add,Complex.star_def,
      Complex.conj_natCast,Complex.conj_ofNat]
    have hs : (-1:ℂ)^(k+i.val+z.val)*(-1:ℂ)^(1+i.val+j.val)*(-1:ℂ)^((r-k)+j.val+z.val) =
        -((-1:ℂ)^(k+(r-k))) := by
      rw [←pow_add,←pow_add,show k+i.val+z.val+(1+i.val+j.val)+(r-k+j.val+z.val)=
        k+(r-k)+1+2*(i.val+j.val+z.val) by omega,pow_add,p878zt_sign_even,mul_one,pow_succ]
      ring
    calc
      _ = ((-1:ℂ)^(k+i.val+z.val)*(-1:ℂ)^(1+i.val+j.val)*(-1:ℂ)^((r-k)+j.val+z.val)) *
        ((((i.val:ℂ)+(j.val:ℂ))/2 * p878zr_phase k (r-k)) *
          (((p878zr_jacobi a b)^k) i z * p878zr_jacobi a b i j * ((p878zr_jacobi a b)^(r-k)) j z)) := by ring
      _ = _ := by rw [hs]; ring
  rw [he]
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re, neg_neg]

theorem originality02_centered_reflect {N : ℕ} (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    p878zr_Qcoeff N (fun i=> -a i) b z r - a z*p878zr_Kcoeff N (fun i=> -a i) b z r =
      -(p878zr_Qcoeff N a b z r + a z*p878zr_Kcoeff N a b z r) := by
  rw [originality02_Q_reflect]
  have h := originality02_moment_reflect (fun i : Fin N => (i.val:ℝ)) a b z r
  have hk : p878zr_Kcoeff N (fun i=> -a i) b z r = p878zr_Kcoeff N a b z r := by
    simpa only [originality02_moment,p878zr_Kcoeff,Complex.ofReal_natCast] using h
  rw [hk]
  ring

theorem originality02_flat_Q {N : ℕ} (b : Fin N → ℝ) (z : Fin N) (r : ℕ) :
    p878zr_Qcoeff N (fun _=>0) b z r = 0 := by
  have h := originality02_Q_reflect (fun _=>0) b z r
  simp only [neg_zero] at h
  linarith

end
end Lanzarini
