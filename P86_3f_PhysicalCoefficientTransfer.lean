import P86_3e_CriticalCoefficientAlgebra

namespace Lanzarini

noncomputable def p86_3f_coeff (N : ℕ) (b : Fin N → ℝ)
    (i : Fin N) (k : ℕ) : ℂ :=
  p86_3d_jet N b k i / (k.factorial : ℂ)

theorem p86_3f_first (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    p86_3f_coeff N b i i.val =
      (-Complex.I)^i.val * (p86_3c_B (p86_3c_edge N b) i.val : ℂ) /
        (i.val.factorial : ℂ) := by
  rw [p86_3f_coeff, p86_3d_first]

theorem p86_3f_second (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    p86_3f_coeff N b i (i.val+2) =
      (-Complex.I)^i.val *
        ((-p86_3c_B (p86_3c_edge N b) i.val *
          p86_3c_S (p86_3c_edge N b) (i.val+1) : ℝ) : ℂ) /
        ((i.val+2).factorial : ℂ) := by
  rw [p86_3f_coeff, p86_3d_second]

theorem p86_3f_locality (N : ℕ) (b : Fin N → ℝ) (i : Fin N)
    (k : ℕ) (h : k < i.val) : p86_3f_coeff N b i k = 0 := by
  rw [p86_3f_coeff, p86_3d_phase_bridge, p86_3c_walk_locality _ _ _ h]
  simp

theorem p86_3f_parity (N : ℕ) (b : Fin N → ℝ) (i : Fin N)
    (k : ℕ) (h : k % 2 ≠ i.val % 2) : p86_3f_coeff N b i k = 0 := by
  rw [p86_3f_coeff, p86_3d_phase_bridge, p86_3c_walk_parity _ _ _ h]
  simp

theorem p86_3f_scaled_center (n A B S T C F G : ℝ)
    (hF : F = (n+1)*(n+2)*G) (hf : F ≠ 0) (hg : G ≠ 0) :
    F * (2*A*(-B*T/F)-2*n*(-A*S/6)*(B/G)+
      (1-n)*C*A*(B/G)) =
      A*B*(-2*T+(n*(n+1)*(n+2)*S)/3+
        (1-n)*(n+1)*(n+2)*C) := by
  field_simp [hf, hg]
  rw [hF]
  ring

theorem p86_3f_factorial (n : ℕ) :
    ((n+2).factorial : ℝ) =
      ((n : ℝ)+1)*((n : ℝ)+2)*(n.factorial : ℝ) := by
  rw [show n+2 = (n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

theorem p86_3f_terminal_coeff (N : ℕ) (b : Fin N → ℝ) (j : ℕ)
    (h : N ≤ j+1) : p86_3c_edge N b j ^ 2 = 0 := by
  rw [p86_3c_terminal N b j h]
  norm_num

#print axioms p86_3f_first
#print axioms p86_3f_second
#print axioms p86_3f_locality
#print axioms p86_3f_parity
#print axioms p86_3f_scaled_center
#print axioms p86_3f_factorial
#print axioms p86_3f_terminal_coeff

end Lanzarini
