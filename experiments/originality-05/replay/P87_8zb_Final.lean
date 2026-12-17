import P87_8zb_Leading
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

def p878zb_B (b : Fin N → ℝ) (m : ℕ) :=
  ∏ k ∈ Finset.range m, if h : k < N then b ⟨k,h⟩ else 0

theorem p878zb_edge (c b : Fin N → ℝ) (z : Fin N) (hz : z.val=0)
    (m : ℕ) (d : Fin N) (hd : d.val=m) :
    (jacobiComplex N c b ^ m) d z = (p878zb_B b m : ℂ) := by
  induction m generalizing d with
  | zero =>
    have : d=z := Fin.ext (by omega)
    simp [this,p878zb_B]
  | succ k ih =>
    let i : Fin N := ⟨k,by omega⟩
    have hi : i.val=k := rfl
    rw [pow_succ',Matrix.mul_apply,Finset.sum_eq_single i]
    · rw [ih i hi]
      have he : jacobiComplex N c b d i = (b i:ℂ) := by
        have h1 : d≠i := by omega
        have h2 : d.val+1≠i.val := by omega
        have h3 : i.val+1=d.val := by omega
        simp [jacobiComplex,jacobiReal,jacobiRealEntry,h1,h2,h3]
      rw [he]
      simp only [p878zb_B,Finset.prod_range_succ,dif_pos (show k<N by omega),Complex.ofReal_mul]
      exact mul_comm _ _
    · intro j _ hj
      by_cases hl : k<j.val
      · rw [p878zb_band _ (p878za_jacobiComplex_band N c b) z j hz k hl,mul_zero]
      rw [p878za_jacobiComplex_band N c b d j (by omega),zero_mul]
    · simp

theorem p878zb_leading (a c b : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (ha : ∀ i : Fin N, i.val < m → a i=c i)
    (z d : Fin N) (hz : z.val=0) (hd : d.val=m) :
    (iteratedDeriv (2*m) (p878zb_Q N a b z) 0 -
      iteratedDeriv (2*m) (p878zb_Q N c b z) 0) / ((2*m).factorial:ℝ) =
    -((a d-c d)*(p878zb_B b m)^2)/(2*(2*(m:ℝ)-1)*(m.factorial:ℝ)^2) := by
  rw [sub_div,← p878zb_Q_deriv,← p878zb_Q_deriv,p878zb_delta a c b m hm ha z d hz hd,
    p878zb_edge c b z hz m d hd]
  have hdiag (u : Fin N → ℝ) : jacobiComplex N u b d d = (u d:ℂ) := by
    simp [jacobiComplex,jacobiReal,jacobiRealEntry]
  rw [hdiag,hdiag,Complex.star_def,Complex.conj_ofReal]
  have he : (1/(2*(2*(m:ℂ)-1)*(m.factorial:ℂ)^2)) *
    ((p878zb_B b m:ℂ)*((a d:ℂ)-(c d:ℂ))*(p878zb_B b m:ℂ)) =
    (((a d-c d)*(p878zb_B b m)^2/(2*(2*(m:ℝ)-1)*(m.factorial:ℝ)^2):ℝ):ℂ) := by
    push_cast
    ring
  rw [he,Complex.ofReal_re,neg_div]
#print axioms p878zb_edge
#print axioms p878zb_leading
end
end Lanzarini
