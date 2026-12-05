import P86_3i_LeibnizLeadingSupport

namespace Lanzarini

-- Physical support of the centered state, without assumptions on higher K jets.
theorem p86_3i1_u_support (N : ℕ) (b : Fin N → ℝ)
    (j : Fin N) (k : ℕ) (hk : k < j.val) :
    p86_3b_u N (fun _ => 0) b
      (fun i => if i.val = 0 then 1 else 0) j k 0 = 0 := by
  unfold p86_3b_u
  apply p86_3g_product_zero _ _ 0 j.val
  · intro l hl
    omega
  · intro l hl
    exact p86_3g_state_zero N b j l hl
  · omega

theorem p86_3i1_physical_wedge_support (N : ℕ) (b : Fin N → ℝ)
    (i j : Fin N) (k : ℕ) (hi : 0 < i.val) (hj : 0 < j.val)
    (hk : k+1 < i.val+j.val) :
    iteratedDeriv k
      (p86_3b_wedge N (fun _ => 0) b
        (fun l => if l.val = 0 then 1 else 0) i j 0) 0 = 0 := by
  rw [p86_3b_wedge_iterated]
  unfold p86_3b_wedge
  have h₁ : p86_3b_product
      (p86_3b_u N (fun _ => 0) b (fun l => if l.val = 0 then 1 else 0) i)
      (fun l => p86_3h_z N b j (l+1)) k 0 0 0 = 0 := by
    apply p86_3g_product_zero _ _ i.val (j.val-1)
    · exact fun l hl => p86_3i1_u_support N b i l hl
    · exact fun l hl => p86_3h_z_zero N b j (l+1) (by omega)
    · omega
  have h₂ : p86_3b_product
      (p86_3b_u N (fun _ => 0) b (fun l => if l.val = 0 then 1 else 0) j)
      (fun l => p86_3h_z N b i (l+1)) k 0 0 0 = 0 := by
    apply p86_3g_product_zero _ _ j.val (i.val-1)
    · exact fun l hl => p86_3i1_u_support N b j l hl
    · exact fun l hl => p86_3h_z_zero N b i (l+1) (by omega)
    · omega
  change _ - _ = (0 : ℂ)
  rw [show _ = 0 from h₁, show _ = 0 from h₂]
  ring

#print axioms p86_3i1_u_support
#print axioms p86_3i1_physical_wedge_support

end Lanzarini
