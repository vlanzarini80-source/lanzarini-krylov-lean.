import P86_3j3_ComparisonCentering

open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

-- Normalized coherent recurrence, with the edge squares encoded by q.
theorem p86_3j4_coherent_recurrence (A B z h hp zp : ℝ) (n : ℕ)
    (hz : zp = 1-A*z^2) (hh : hp = -(A+B)*z*h) :
    hp*z^(n+1) + h*((n:ℝ)+1)*z^n*zp =
      ((n:ℝ)+1)*h*z^n - (A*((n:ℝ)+2)+B)*h*z^(n+2) := by
  rw [hz, hh]
  simp only [pow_succ]
  ring

theorem p86_3j4_coherent_zero (A B z h hp : ℝ)
    (hh : hp = -(A+B)*z*h) :
    hp = -p86_3e_q A B 1 * (h*z) := by
  rw [hh]
  norm_num [p86_3e_q]
  <;> ring

-- Cleared denominator identity: velocity is proportional to centered position.
theorem p86_3j4_centered_velocity (A B z h K : ℝ) (n : ℕ)
    (hK : (1-A*z^2)*K = (A+B)*z^2) :
    z*(h*z^n*((n:ℝ)-(A*((n:ℝ)+1)+B)*z^2)) =
      z*(1-A*z^2)*((n:ℝ)-K)*(h*z^n) := by
  linear_combination z*h*z^n*hK

-- The zero site is included; no division by z or amplitudes is needed.
theorem p86_3j4_coherent_wedge (A B z K x y : ℝ) (i j : ℕ)
    (hK : (1-A*z^2)*K = (A+B)*z^2) :
    ((i:ℝ)-K)*x*(y*((j:ℝ)-(A*((j:ℝ)+1)+B)*z^2)) -
    ((j:ℝ)-K)*y*(x*((i:ℝ)-(A*((i:ℝ)+1)+B)*z^2)) = 0 := by
  linear_combination ((i:ℝ)-(j:ℝ))*x*y*hK

-- A finite truncation agrees with an arbitrary formal edge sequence on the prefix.
def p86_3j4_truncate (N : ℕ) (c : ℕ → ℝ) : Fin N → ℝ :=
  fun j => c j.val

theorem p86_3j4_truncate_prefix (N ell : ℕ) (c : ℕ → ℝ)
    (hN : ell < N) (a : ℕ) (ha : a < ell) :
    p86_3c_edge N (p86_3j4_truncate N c) a = c a := by
  simp [p86_3c_edge, p86_3j4_truncate, show a+1 < N by omega]

theorem p86_3j4_truncate_walk (N ell : ℕ) (c : ℕ → ℝ)
    (hN : ell < N) (k j : ℕ) (hj : j ≤ ell)
    (hk : k+j < 2*ell+2) :
    p86_3c_walk (p86_3c_edge N (p86_3j4_truncate N c)) k j =
      p86_3c_walk c k j :=
  p86_3j2_walk_agreement _ _ ell
    (fun a ha => p86_3j4_truncate_prefix N ell c hN a ha) k j hj hk

theorem p86_3j4_truncate_terminal (N : ℕ) (c : ℕ → ℝ) (a : ℕ)
    (ha : N ≤ a+1) :
    p86_3c_edge N (p86_3j4_truncate N c) a = 0 :=
  p86_3c_terminal N _ a ha

theorem p86_3j4_physical_prefix (N ell : ℕ) (b : Fin N → ℝ)
    (c : ℕ → ℝ) (hN : ell < N)
    (h : ∀ a < ell, p86_3c_edge N b a = c a) :
    ∀ a < ell, p86_3c_edge N b a =
      p86_3c_edge N (p86_3j4_truncate N c) a := by
  intro a ha
  rw [p86_3j4_truncate_prefix N ell c hN a ha, h a ha]

theorem p86_3j4_physical_centering_bound (N ell : ℕ) (b : Fin N → ℝ)
    (c : ℕ → ℝ) (hN : ell < N)
    (h : ∀ a < ell, p86_3c_edge N b a = c a) :
    (fun t : ℝ => ((p86_3h_K N b t -
      p86_3h_K N (p86_3j4_truncate N c) t : ℝ) : ℂ)) =O[𝓝 0]
      (fun t : ℝ => t^(2*ell+2)) :=
  p86_3j3_centering_bound N b (p86_3j4_truncate N c) ell
    (p86_3j4_physical_prefix N ell b c hN h)

#print axioms p86_3j4_physical_prefix
#print axioms p86_3j4_physical_centering_bound
#print axioms p86_3j4_coherent_recurrence
#print axioms p86_3j4_coherent_zero
#print axioms p86_3j4_centered_velocity
#print axioms p86_3j4_coherent_wedge
#print axioms p86_3j4_truncate_prefix
#print axioms p86_3j4_truncate_walk
#print axioms p86_3j4_truncate_terminal
end
end Lanzarini
