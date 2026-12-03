import P85_3_GeneralPhysicalVarianceAndDeficitJets

namespace Lanzarini

-- Arbitrary finite dimension, with the initial state explicit.
noncomputable def p86_1_K (n : ℕ) (a b : Fin n → ℝ)
    (psi : Fin n → ℂ) : ℕ → ℝ → ℝ :=
  p85_2_momentJet n a b psi (fun j => (j.val : ℝ))

noncomputable def p86_1_M (n : ℕ) (a b : Fin n → ℝ)
    (psi : Fin n → ℂ) : ℕ → ℝ → ℝ :=
  p85_2_momentJet n a b psi (fun j => (j.val : ℝ)^2)

noncomputable def p86_1_V (n : ℕ) (a b : Fin n → ℝ)
    (psi : Fin n → ℂ) (k : ℕ) (t : ℝ) : ℝ :=
  p86_1_M n a b psi k t -
    p85_3_realPairJet (p86_1_K n a b psi) (p86_1_K n a b psi) k 0 0 t

theorem p86_1_K_step (n : ℕ) (a b : Fin n → ℝ) (psi : Fin n → ℂ)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (p86_1_K n a b psi k) (p86_1_K n a b psi (k+1) t) t :=
  p85_2_momentJet_hasDerivAt n a b psi _ k t

theorem p86_1_M_step (n : ℕ) (a b : Fin n → ℝ) (psi : Fin n → ℂ)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (p86_1_M n a b psi k) (p86_1_M n a b psi (k+1) t) t :=
  p85_2_momentJet_hasDerivAt n a b psi _ k t

theorem p86_1_V_step (n : ℕ) (a b : Fin n → ℝ) (psi : Fin n → ℂ)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (p86_1_V n a b psi k) (p86_1_V n a b psi (k+1) t) t :=
  (p86_1_M_step n a b psi k t).sub
    (p85_3_realPairJet_hasDerivAt _ _ (p86_1_K_step n a b psi)
      (p86_1_K_step n a b psi) k 0 0 t)

theorem p86_1_V_physical (n : ℕ) (a b : Fin n → ℝ) (psi : Fin n → ℂ)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ =>
      (∑ j : Fin n, (j.val : ℝ)^2 * Complex.normSq (jacobiState n a b s psi j)) -
      (∑ j : Fin n, (j.val : ℝ) * Complex.normSq (jacobiState n a b s psi j))^2) t =
    p86_1_V n a b psi k t := by
  have h : (fun s : ℝ =>
      (∑ j : Fin n, (j.val : ℝ)^2 * Complex.normSq (jacobiState n a b s psi j)) -
      (∑ j : Fin n, (j.val : ℝ) * Complex.normSq (jacobiState n a b s psi j))^2) =
      p86_1_V n a b psi 0 := by
    funext s
    simp only [p86_1_V, p86_1_K, p86_1_M, p85_3_realPairJet,
      p85_2_momentJet, p85_2_probabilityJet_zero, pow_two]
  rw [h]
  exact p85_2_tower_iteratedDeriv _ (p86_1_V_step n a b psi) k t

theorem p86_1_four_site (p q r d e f : ℝ) (k : ℕ) (t : ℝ) :
    p86_1_V 4 (p84_a d e f) (p84_b p q r) p81_e0 k t =
      p85_3_VJet p q r d e f k t := by
  rfl

#print axioms p86_1_K_step
#print axioms p86_1_M_step
#print axioms p86_1_V_step
#print axioms p86_1_V_physical
#print axioms p86_1_four_site

end Lanzarini
