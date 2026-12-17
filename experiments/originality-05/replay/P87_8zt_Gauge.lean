import P87_8zs_PhysicalSplit
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem p878zt_sign_even (n : ℕ) : (-1:ℂ)^(2*n)=1 := by rw [pow_mul]; norm_num

theorem p878zt_jacobi_neg {N : ℕ} (a : Fin N → ℝ) (i j : Fin N) :
    p878zr_jacobi (fun k => -a k) (fun _ => 1) i j =
      (-1:ℂ)^(1+i.val+j.val)*p878zr_jacobi a (fun _ => 1) i j := by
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

theorem p878zt_sign_add_cancel (u v w : ℕ) :
    (-1:ℂ)^(u+w)*(-1:ℂ)^(v+w)=(-1:ℂ)^(u+v) := by
  rw [←pow_add,show u+w+(v+w)=u+v+2*w by omega,pow_add,p878zt_sign_even,mul_one]

theorem p878zt_power_neg {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (i j : Fin N) :
    ((p878zr_jacobi (fun k => -a k) (fun _ => 1))^n) i j =
      (-1:ℂ)^(n+i.val+j.val)*((p878zr_jacobi a (fun _ => 1))^n) i j := by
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
    rw [ih,p878zt_jacobi_neg]
    have hs : (-1:ℂ)^(n+i.val+k.val)*(-1:ℂ)^(1+k.val+j.val)=(-1:ℂ)^(n+1+i.val+j.val) := by
      rw [show 1+k.val+j.val=1+j.val+k.val by omega,p878zt_sign_add_cancel]
      congr 1
      omega
    rw [←hs]
    ring

theorem p878zt_jacobi_real {N : ℕ} (a : Fin N → ℝ) (i j : Fin N) :
    star (p878zr_jacobi a (fun _ => 1) i j) = p878zr_jacobi a (fun _ => 1) i j := by
  simp [p878zr_jacobi]

theorem p878zt_power_real {N : ℕ} (a : Fin N → ℝ) (n : ℕ) (i j : Fin N) :
    star (((p878zr_jacobi a (fun _ => 1))^n) i j) = ((p878zr_jacobi a (fun _ => 1))^n) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,star_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [star_mul,ih,p878zt_jacobi_real]
    ring

theorem p878zt_phase_star (k l : ℕ) :
    star (p878zr_phase k l) = (-1:ℂ)^(k+l)*p878zr_phase k l := by
  unfold p878zr_phase
  have he (n : ℕ) : star ((-Complex.I)^n/(n.factorial:ℂ)) =
      (-1:ℂ)^n*((-Complex.I)^n/(n.factorial:ℂ)) := by
    rw [star_div₀,star_pow]
    simp only [star_neg,Complex.star_def,Complex.conj_I,neg_neg,Complex.conj_natCast]
    rw [←mul_div_assoc,←mul_pow]
    ring_nf
  rw [star_mul,star_star,he l]
  -- conjugating the first factor twice and applying the same identity once more
  have hh (n : ℕ) : (-Complex.I)^n/(n.factorial:ℂ)=
     (-1:ℂ)^n * star ((-Complex.I)^n/(n.factorial:ℂ)) := by
    rw [he,←mul_assoc,←pow_add,show n+n=2*n by omega,p878zt_sign_even,one_mul]
  calc
    _ = ((-1:ℂ)^l*((-Complex.I)^l/(l.factorial:ℂ)))*((-1:ℂ)^k*star ((-Complex.I)^k/(k.factorial:ℂ))) := by rw [←hh k]
    _ = _ := by rw [pow_add]; ring

end
end Lanzarini
