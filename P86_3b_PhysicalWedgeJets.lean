import P86_3_OffDiagonalDefectRecurrences

namespace Lanzarini

-- Unconjugated Leibniz tower for complex wedge coordinates.
noncomputable def p86_3b_product (X Y : ℕ → ℝ → ℂ) :
    ℕ → ℕ → ℕ → ℝ → ℂ
  | 0, i, j, t => X i t * Y j t
  | k+1, i, j, t =>
    p86_3b_product X Y k (i+1) j t +
    p86_3b_product X Y k i (j+1) t

theorem p86_3b_product_step (X Y : ℕ → ℝ → ℂ)
    (hX : ∀ k t, HasDerivAt (X k) (X (k+1) t) t)
    (hY : ∀ k t, HasDerivAt (Y k) (Y (k+1) t) t)
    (k i j : ℕ) (t : ℝ) :
    HasDerivAt (p86_3b_product X Y k i j)
      (p86_3b_product X Y (k+1) i j t) t := by
  induction k generalizing i j with
  | zero =>
    simpa only [p86_3b_product] using (hX i t).mul (hY j t)
  | succ k ih =>
    simpa only [p86_3b_product] using
      (ih (i+1) j).add (ih i (j+1))

theorem p86_3b_complex_tower (X : ℕ → ℝ → ℂ)
    (hX : ∀ k t, HasDerivAt (X k) (X (k+1) t) t)
    (k : ℕ) (t : ℝ) :
    iteratedDeriv k (X 0) t = X k t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (X 0) = X k := by
      funext s
      exact ih s
    rw [iteratedDeriv_succ, hfun]
    exact (hX k t).deriv

noncomputable def p86_3b_center (N : ℕ) (a b : Fin N → ℝ)
    (psi : Fin N → ℂ) (j : Fin N) (k : ℕ) (t : ℝ) : ℂ :=
  (if k = 0 then (j.val : ℂ) else 0) -
    (p86_1_K N a b psi k t : ℂ)

theorem p86_3b_center_step (N : ℕ) (a b : Fin N → ℝ)
    (psi : Fin N → ℂ) (j : Fin N) (k : ℕ) (t : ℝ) :
    HasDerivAt (p86_3b_center N a b psi j k)
      (p86_3b_center N a b psi j (k+1) t) t := by
  have h := (p86_1_K_step N a b psi k t).ofReal_comp
  simpa [p86_3b_center] using
    (hasDerivAt_const t (if k = 0 then (j.val : ℂ) else 0)).sub h

noncomputable def p86_3b_u (N : ℕ) (a b : Fin N → ℝ)
    (psi : Fin N → ℂ) (j : Fin N) (k : ℕ) (t : ℝ) : ℂ :=
  p86_3b_product (p86_3b_center N a b psi j)
    (p85_2_z N a b psi j) k 0 0 t

theorem p86_3b_u_step (N : ℕ) (a b : Fin N → ℝ)
    (psi : Fin N → ℂ) (j : Fin N) (k : ℕ) (t : ℝ) :
    HasDerivAt (p86_3b_u N a b psi j k)
      (p86_3b_u N a b psi j (k+1) t) t :=
  p86_3b_product_step _ _ (p86_3b_center_step N a b psi j)
    (p85_2_z_hasDerivAt N a b psi j) k 0 0 t

noncomputable def p86_3b_wedge (N : ℕ) (a b : Fin N → ℝ)
    (psi : Fin N → ℂ) (i j : Fin N) (k : ℕ) (t : ℝ) : ℂ :=
  p86_3b_product (p86_3b_u N a b psi i)
    (fun l => p85_2_z N a b psi j (l+1)) k 0 0 t -
  p86_3b_product (p86_3b_u N a b psi j)
    (fun l => p85_2_z N a b psi i (l+1)) k 0 0 t

theorem p86_3b_wedge_step (N : ℕ) (a b : Fin N → ℝ)
    (psi : Fin N → ℂ) (i j : Fin N) (k : ℕ) (t : ℝ) :
    HasDerivAt (p86_3b_wedge N a b psi i j k)
      (p86_3b_wedge N a b psi i j (k+1) t) t :=
  (p86_3b_product_step _ _ (p86_3b_u_step N a b psi i)
    (fun l s => p85_2_z_hasDerivAt N a b psi j (l+1) s) k 0 0 t).sub
  (p86_3b_product_step _ _ (p86_3b_u_step N a b psi j)
    (fun l s => p85_2_z_hasDerivAt N a b psi i (l+1) s) k 0 0 t)

theorem p86_3b_wedge_iterated (N : ℕ) (a b : Fin N → ℝ)
    (psi : Fin N → ℂ) (i j : Fin N) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (p86_3b_wedge N a b psi i j 0) t =
      p86_3b_wedge N a b psi i j k t :=
  p86_3b_complex_tower _ (p86_3b_wedge_step N a b psi i j) k t

theorem p86_3b_plucker (u v : ℕ → ℂ) (i j l : ℕ) :
    u l * (u i * v j - u j * v i) =
    u i * (u l * v j - u j * v l) -
    u j * (u l * v i - u i * v l) := by ring

#print axioms p86_3b_product_step
#print axioms p86_3b_complex_tower
#print axioms p86_3b_center_step
#print axioms p86_3b_u_step
#print axioms p86_3b_wedge_step
#print axioms p86_3b_wedge_iterated
#print axioms p86_3b_plucker

end Lanzarini
