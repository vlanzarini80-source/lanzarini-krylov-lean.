import P86_3c_RealWalkTwoTermJets

namespace Lanzarini

noncomputable def p86_3d_jet (N : ℕ) (b : Fin N → ℝ)
    (k : ℕ) (i : Fin N) : ℂ :=
  iteratedDeriv k (fun t : ℝ => jacobiState N (fun _ => 0) b t
    (fun j => if j.val = 0 then 1 else 0) i) 0

theorem p86_3d_edge_inside (N : ℕ) (b : Fin N → ℝ)
    (i : Fin N) (h : i.val+1 < N) :
    p86_3c_edge N b i.val = b i := by
  simp [p86_3c_edge, h]

theorem p86_3d_phase_forward (j : ℕ) :
    (-Complex.I) * (-Complex.I)^j = (-Complex.I)^(j+1) := by
  rw [pow_succ]
  ring

theorem p86_3d_phase_backward (j : ℕ) :
    (-Complex.I) * (-Complex.I)^(j+1) = -((-Complex.I)^j) := by
  rw [pow_succ]
  calc
    _ = (-Complex.I)^j * (Complex.I * Complex.I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

theorem p86_3d_phase_bridge (N : ℕ) (b : Fin N → ℝ)
    (k : ℕ) (i : Fin N) :
    p86_3d_jet N b k i =
      (-Complex.I)^i.val * (p86_3c_walk (p86_3c_edge N b) k i.val : ℂ) := by
  induction k generalizing i with
  | zero =>
    simp only [p86_3d_jet, iteratedDeriv_zero, jacobiState_zero, p86_3c_walk]
    split <;> rename_i h
    · simp [h]
    · simp [h]
  | succ k ih =>
    have hiN := i.isLt
    let z : Fin N := ⟨0, by omega⟩
    have hz (j : Fin N) : (j = z) ↔ j.val = 0 := by
      constructor
      · intro h; subst j; rfl
      · intro h; exact Fin.ext h
    have hr := p86_3_physical_jet_recurrence N (fun _ => 0) b k i z
    simp only [hz] at hr
    change p86_3d_jet N b (k+1) i =
      ∑ j : Fin N, (((-Complex.I) • jacobiComplex N (fun _ => 0) b) :
        Matrix (Fin N) (Fin N) ℂ) i j * p86_3d_jet N b k j at hr
    rw [hr]
    simp only [ih, Matrix.smul_apply, smul_eq_mul]
    have hs (j : Fin N) :
        jacobiComplex N (fun _ => 0) b i j =
        (if i.val+1 = j.val then (b i : ℂ) else 0) +
        (if j.val+1 = i.val then (b j : ℂ) else 0) := by
      by_cases he : i = j
      · subst j; simp [jacobiComplex, jacobiReal, jacobiRealEntry]
      · by_cases hf : i.val+1 = j.val
        · have hb : j.val+1 ≠ i.val := by omega
          simp [jacobiComplex, jacobiReal, jacobiRealEntry, he, hf, hb]
        · by_cases hb : j.val+1 = i.val <;>
            simp [jacobiComplex, jacobiReal, jacobiRealEntry, he, hf, hb]
    simp only [hs, mul_add, add_mul, Finset.sum_add_distrib]
    by_cases hu : i.val+1 < N
    · let u : Fin N := ⟨i.val+1, hu⟩
      have hU (j : Fin N) : (i.val+1 = j.val) ↔ j = u := by
        constructor
        · intro h; exact Fin.ext h.symm
        · intro h; subst j; rfl
      simp only [hU, mul_ite, ite_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hl : i.val = 0
      · have hL (j : Fin N) : ¬ j.val+1 = i.val := by omega
        simp only [hL, if_false, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        have hEdge : p86_3c_edge N b 0 = b i := by
          simpa only [hl] using p86_3d_edge_inside N b i hu
        have hUv : u.val = 1 := by dsimp [u]; omega
        rw [hl, hUv]
        simp only [p86_3c_walk, hEdge, Complex.ofReal_mul, Complex.ofReal_neg, pow_zero, pow_one, one_mul]
        calc
          _ = (Complex.I * Complex.I) * (b i : ℂ) *
            (p86_3c_walk (p86_3c_edge N b) k 1 : ℂ) := by ring
          _ = _ := by rw [Complex.I_mul_I]; ring
      · let l : Fin N := ⟨i.val-1, by omega⟩
        have hL (j : Fin N) : (j.val+1 = i.val) ↔ j = l := by
          constructor
          · intro h; apply Fin.ext; dsimp [l]; omega
          · intro h; subst j; dsimp [l]; omega
        simp only [hL, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have hi : i.val = l.val+1 := by dsimp [l]; omega
        have he : p86_3c_edge N b l.val = b l :=
          p86_3d_edge_inside N b l (by omega)
        have hu' : p86_3c_edge N b i.val = b i := p86_3d_edge_inside N b i hu
        have hv : u.val = l.val+2 := by dsimp [u]; omega
        rw [hi]
        simp only [p86_3c_walk, Complex.ofReal_sub, Complex.ofReal_mul]
        rw [← hi, he, hu', hv]
        rw [hi]
        simp only [pow_succ]
        ring_nf
        simp [Complex.I_mul_I] <;> ring
    · have hU (j : Fin N) : ¬ i.val+1 = j.val := by omega
      simp only [hU, if_false, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
      have he := p86_3c_terminal N b i.val (by omega)
      by_cases hl : i.val = 0
      · have hL (j : Fin N) : ¬ j.val+1 = i.val := by omega
        simp [hL, hl, p86_3c_walk, show p86_3c_edge N b 0 = 0 by simpa [hl] using he]
      · let l : Fin N := ⟨i.val-1, by omega⟩
        have hL (j : Fin N) : (j.val+1 = i.val) ↔ j = l := by
          constructor
          · intro h; apply Fin.ext; dsimp [l]; omega
          · intro h; subst j; dsimp [l]; omega
        simp only [hL, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have hi : i.val = l.val+1 := by dsimp [l]; omega
        have he' : p86_3c_edge N b l.val = b l :=
          p86_3d_edge_inside N b l (by omega)
        rw [hi]
        simp only [p86_3c_walk, Complex.ofReal_sub, Complex.ofReal_mul]
        rw [← hi, he, he']
        simp [hi, pow_succ] <;> ring

theorem p86_3d_first (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    p86_3d_jet N b i.val i =
      (-Complex.I)^i.val * (p86_3c_B (p86_3c_edge N b) i.val : ℂ) := by
  rw [p86_3d_phase_bridge, p86_3c_walk_first]

theorem p86_3d_second (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    p86_3d_jet N b (i.val+2) i =
      (-Complex.I)^i.val *
        ((-p86_3c_B (p86_3c_edge N b) i.val *
          p86_3c_S (p86_3c_edge N b) (i.val+1) : ℝ) : ℂ) := by
  rw [p86_3d_phase_bridge, p86_3c_walk_second]

theorem p86_3d_next_zero (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    p86_3d_jet N b (i.val+1) i = 0 := by
  rw [p86_3d_phase_bridge, p86_3c_walk_next_zero]
  simp

theorem p86_3d_third_zero (N : ℕ) (b : Fin N → ℝ) (i : Fin N) :
    p86_3d_jet N b (i.val+3) i = 0 := by
  rw [p86_3d_phase_bridge, p86_3c_walk_third_zero]
  simp

#print axioms p86_3d_edge_inside
#print axioms p86_3d_phase_forward
#print axioms p86_3d_phase_backward
#print axioms p86_3d_phase_bridge
#print axioms p86_3d_first
#print axioms p86_3d_second
#print axioms p86_3d_next_zero
#print axioms p86_3d_third_zero

end Lanzarini
