import P87_8zd_Locality
import P87_8zd_CutSum
import P87_8zb_Final
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
variable {N : ℕ}

def p878zd_w (m k : ℕ) : ℂ :=
  ((min k (2*m-k) : ℕ):ℂ) * p878zb_phase k (2*m-k)

theorem p878zd_pair (m k : ℕ) (hk : k < m) :
    p878zd_w m k + p878zd_w m (2*m-k) =
      (-1:ℂ)^(m-k)*(2*k)/((k.factorial:ℂ)*((2*m-k).factorial:ℂ)) := by
  unfold p878zd_w
  rw [show 2*m-(2*m-k)=k by omega,p878zb_phase_right m k hk.le,p878zb_phase_left m k hk.le]
  simp only [min_eq_left (show k ≤ 2*m-k by omega),min_eq_right (show k ≤ 2*m-k by omega)]
  ring

theorem p878zd_mid (m : ℕ) : p878zd_w m m = (m:ℂ)/(m.factorial:ℂ)^2 := by
  have h := p878zb_phase_left m m le_rfl
  rw [show 2*m-m=m by omega] at h
  unfold p878zd_w
  rw [show 2*m-m=m by omega,h]
  simp [pow_two]
  <;> ring

theorem p878zd_sum_weights (m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range (2*m+1), p878zd_w m k) =
      (m:ℂ)/((2*(m:ℂ)-1)*(m.factorial:ℂ)^2) := by
  rw [show 2*m+1=m+(m+1) by omega,Finset.sum_range_add,
    Finset.sum_range_succ',←Finset.sum_range_reflect (fun i => p878zd_w m (m+(i+1))) m]
  simp only [add_zero,p878zd_mid]
  have h := congrArg (fun x : ℝ => (x:ℂ)) (p878zd_sum m hm)
  push_cast at h
  rw [← h,add_comm _ ((m:ℂ)/_),←add_assoc,add_comm _ ((m:ℂ)/_),add_assoc,
    ←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hl := Finset.mem_range.mp hi
  convert p878zd_pair m i hl using 2 <;> congr 1 <;> omega

-- K uses the original number expectation, not the anticommutator.
def p878zd_Kcoeff (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (r : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (r+1), ∑ i : Fin N,
    (i.val:ℂ)*p878zb_phase k (r-k)*p878zd_U (jacobiComplex N a b) z i k (r-k)).re

theorem p878zd_jacobi_prefix (a c b d : Fin N → ℝ) (m : ℕ)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i) :
    p878zd_Prefix (jacobiComplex N a b) (jacobiComplex N c d) m := by
  intro i j hi hj
  by_cases he : i=j
  · subst j
    simp [jacobiComplex,jacobiReal,jacobiRealEntry,ha i hi]
  by_cases h1 : i.val+1=j.val
  · simp [jacobiComplex,jacobiReal,jacobiRealEntry,he,h1,hb i (by omega)]
  by_cases h2 : j.val+1=i.val
  · simp [jacobiComplex,jacobiReal,jacobiRealEntry,he,h1,h2,hb j (by omega)]
  · simp [jacobiComplex,jacobiReal,jacobiRealEntry,he,h1,h2]

theorem p878zd_K_below (a c b d : Fin N → ℝ) (m r : ℕ)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i)
    (z : Fin N) (hz : z.val=0) (hr : r<2*m) :
    p878zd_Kcoeff N a b z r = p878zd_Kcoeff N c d z r := by
  unfold p878zd_Kcoeff
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro i _
  rw [p878zd_U_below _ _ (p878za_jacobiComplex_band N a b) (p878za_jacobiComplex_band N c d)
    m (p878zd_jacobi_prefix a c b d m ha hb) z i hz k (r-k) (by have := Finset.mem_range.mp hk; omega)]

theorem p878zd_K_leading_prod (a c b d : Fin N → ℝ) (m : ℕ) (hm : 1 ≤ m)
    (ha : ∀ i, i.val < m → a i=c i) (hb : ∀ i, i.val+1 < m → b i=d i)
    (z u : Fin N) (hz : z.val=0) (hu : u.val=m) :
    p878zd_Kcoeff N a b z (2*m) - p878zd_Kcoeff N c d z (2*m) =
    (m:ℝ)*((p878zb_B b m)^2-(p878zb_B d m)^2)/((2*(m:ℝ)-1)*(m.factorial:ℝ)^2) := by
  unfold p878zd_Kcoeff
  rw [←Complex.sub_re,←Finset.sum_sub_distrib]
  simp only [←Finset.sum_sub_distrib,←mul_sub]
  have he : (∑ k ∈ Finset.range (2*m+1), ∑ i : Fin N,
      (i.val:ℂ)*p878zb_phase k (2*m-k)*
        (p878zd_U (jacobiComplex N a b) z i k (2*m-k)-p878zd_U (jacobiComplex N c d) z i k (2*m-k))) =
      (∑ k ∈ Finset.range (2*m+1), p878zd_w m k)*
        (p878zd_U (jacobiComplex N a b) z u m m-p878zd_U (jacobiComplex N c d) z u m m) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    exact p878zd_U_cut _ _ (p878za_jacobiComplex_band N a b) (p878za_jacobiComplex_band N c d)
      (jacobiComplex_conjTranspose N a b) (jacobiComplex_conjTranspose N c d) m
      (p878zd_jacobi_prefix a c b d m ha hb) z u hz hu k (2*m-k)
      (by have := Finset.mem_range.mp hk; omega) (p878zb_phase k (2*m-k))
  rw [he,p878zd_sum_weights m hm]
  simp only [p878zd_U,p878zb_edge a b z hz m u hu,p878zb_edge c d z hz m u hu,Complex.star_def,Complex.conj_ofReal]
  have h : ((m:ℂ)/((2*(m:ℂ)-1)*(m.factorial:ℂ)^2) *
      ((p878zb_B b m:ℂ)*(p878zb_B b m:ℂ)-(p878zb_B d m:ℂ)*(p878zb_B d m:ℂ))) =
      (((m:ℝ)*((p878zb_B b m)^2-(p878zb_B d m)^2)/((2*(m:ℝ)-1)*(m.factorial:ℝ)^2)):ℂ) := by
    push_cast
    ring
  rw [h]
  norm_cast

#print axioms p878zd_pair
#print axioms p878zd_mid
#print axioms p878zd_sum_weights
#print axioms p878zd_jacobi_prefix
#print axioms p878zd_K_below
#print axioms p878zd_K_leading_prod
end
end Lanzarini
