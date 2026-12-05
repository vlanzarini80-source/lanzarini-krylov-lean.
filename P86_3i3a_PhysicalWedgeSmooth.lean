import P86_3i3_PhysicalWedgeParity

namespace Lanzarini
noncomputable section

theorem p86_3i3_smooth (N : ℕ) (b : Fin N → ℝ) (i j : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (p86_3i2_wedge N b i j 0) := by
  apply contDiff_iff_iteratedDeriv.mpr
  constructor
  · intro k hk
    have h : iteratedDeriv k (p86_3i2_wedge N b i j 0) =
        p86_3i2_wedge N b i j k := by
      funext t
      exact p86_3b_wedge_iterated N (fun _ => 0) b
        (fun l => if l.val = 0 then 1 else 0) i j k t
    rw [h]
    exact continuous_iff_continuousAt.mpr fun t =>
      (p86_3b_wedge_step N (fun _ => 0) b
        (fun l => if l.val = 0 then 1 else 0) i j k t).continuousAt
  · intro k hk
    have h : iteratedDeriv k (p86_3i2_wedge N b i j 0) =
        p86_3i2_wedge N b i j k := by
      funext t
      exact p86_3b_wedge_iterated N (fun _ => 0) b
        (fun l => if l.val = 0 then 1 else 0) i j k t
    rw [h]
    intro t
    exact (p86_3b_wedge_step N (fun _ => 0) b
      (fun l => if l.val = 0 then 1 else 0) i j k t).differentiableAt

#print axioms p86_3i3_smooth
#print taylorWithinEval
#check iteratedDerivWithin_eq_iteratedDeriv
#find ContDiff ℝ _ _ → Asymptotics.IsBigO _ _ _
end
end Lanzarini
