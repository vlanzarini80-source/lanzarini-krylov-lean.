import P87_8zb_Sum
import P87_8zb_Depth
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 1500000
def p878zb_phase (k l : ℕ) : ℂ :=
  star ((-Complex.I)^k/(k.factorial:ℂ)) * ((-Complex.I)^l/(l.factorial:ℂ))

theorem p878zb_phase_left (m k : ℕ) (hk : k ≤ m) :
    p878zb_phase k (2*m-k) =
      (-1:ℂ)^(m-k)/((k.factorial:ℂ)*((2*m-k).factorial:ℂ)) := by
  have he : Complex.I^k * (-Complex.I)^(2*m-k) = (-1:ℂ)^(m-k) := by
    rw [show 2*m-k=k+2*(m-k) by omega,pow_add,←mul_assoc,←mul_pow,pow_mul]
    simp [Complex.I_sq]
  unfold p878zb_phase
  rw [Complex.star_def,map_div₀,map_pow,map_neg,Complex.conj_I,neg_neg,map_natCast,
    div_mul_div_comm,he]

theorem p878zb_phase_right (m k : ℕ) (hk : k ≤ m) :
    p878zb_phase (2*m-k) k = p878zb_phase k (2*m-k) := by
  have he : p878zb_phase (2*m-k) k = star (p878zb_phase k (2*m-k)) := by
    simp [p878zb_phase,mul_comm]
  rw [he,p878zb_phase_left m k hk,Complex.star_def]
  simp

def p878zb_w (m k : ℕ) : ℂ :=
  (p878zb_weight k (2*m-k):ℂ)/2 * p878zb_phase k (2*m-k)

theorem p878zb_pair (m k : ℕ) (hk : k < m) :
    p878zb_w m k + p878zb_w m (2*m-k) =
      (-1:ℂ)^(m-k)*(2*k+1)/((k.factorial:ℂ)*((2*m-k).factorial:ℂ)) := by
  unfold p878zb_w
  rw [show 2*m-(2*m-k)=k by omega,p878zb_phase_right m k hk.le,p878zb_phase_left m k hk.le]
  simp only [p878zb_weight,if_neg (show k ≠ 2*m-k by omega),
    if_neg (show 2*m-k ≠ k by omega),min_eq_left (show k ≤ 2*m-k by omega),
    min_eq_right (show k ≤ 2*m-k by omega)]
  push_cast
  ring

theorem p878zb_mid (m : ℕ) :
    p878zb_w m m = (m:ℂ)/(m.factorial:ℂ)^2 := by
  have h := p878zb_phase_left m m le_rfl
  rw [show 2*m-m=m by omega] at h
  unfold p878zb_w
  rw [show 2*m-m=m by omega,h]
  simp [p878zb_weight,pow_two]
  <;> ring

theorem p878zb_sum_weights (m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range (2*m+1), p878zb_w m k) =
      1/(2*(2*(m:ℂ)-1)*(m.factorial:ℂ)^2) := by
  rw [show 2*m+1=m+(m+1) by omega,Finset.sum_range_add,
    Finset.sum_range_succ',←Finset.sum_range_reflect (fun i => p878zb_w m (m+(i+1))) m]
  simp only [add_zero,p878zb_mid]
  have h := congrArg (fun x : ℝ => (x:ℂ)) (p878zb_sum m hm)
  push_cast at h
  rw [← h,add_comm _ ((m:ℂ)/_),←add_assoc,add_comm _ ((m:ℂ)/_),add_assoc,
    ←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hl := Finset.mem_range.mp hi
  convert p878zb_pair m i hl using 2 <;> congr 1 <;> omega
#print axioms p878zb_phase_left
#print axioms p878zb_phase_right
#print axioms p878zb_pair
#print axioms p878zb_mid
#print axioms p878zb_sum_weights
end
end Lanzarini
