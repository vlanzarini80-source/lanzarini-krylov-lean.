import P87_8zm_Factorial
import P87_8zm_Instances
namespace Lanzarini
noncomputable section

def p878zm_optimal (A β R : ℝ) (w v : ℕ → ℝ) (δ : ℝ) : ℝ :=
  sSup {E : ℝ | ∃ a b c d : ℕ → ℝ, p878zl_admissible A β a b ∧
    p878zl_admissible A β c d ∧ p878zl_dataDist R a b c d ≤ δ ∧
    E = p878zl_paramDist w v a b c d}

theorem p878zm_optimal_bdd (A β R W δ : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) :
    BddAbove {E : ℝ | ∃ a b c d : ℕ → ℝ, p878zl_admissible A β a b ∧
    p878zl_admissible A β c d ∧ p878zl_dataDist R a b c d ≤ δ ∧
    E = p878zl_paramDist w v a b c d} := by
  refine ⟨W*(2*A),?_⟩
  rintro E ⟨a,b,c,d,ha,hc,hd,rfl⟩
  apply (p878zl_param_le_iff A β W hA hβ w v a b c d hw ha hc _).mpr
  exact ⟨fun n => mul_le_mul (hw.2.1 n).2 (p878zl_parameter_bounds A β hβ a b c d ha hc n).1 (abs_nonneg _) hw.1,
    fun n => mul_le_mul (hw.2.2 n).2 (p878zl_parameter_bounds A β hβ a b c d ha hc n).2 (abs_nonneg _) hw.1⟩

theorem p878zm_optimal_diag (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A)
    (hR : 0 ≤ R) (w v : ℕ → ℝ) (hw : p878zl_weights W w v) (m : ℕ) (hm : 1 ≤ m) :
    w m ≤ p878zm_optimal A β R w v (p878zm_tailBound A R m) := by
  obtain ⟨hd,hp⟩ := p878zl_diag_modulus_lower A β R W hA hβ hβA hR w v hw m hm
  refine hp.trans (le_csSup (p878zm_optimal_bdd A β R W _ hA hβ w v hw) ?_)
  exact ⟨p878zk_bump m,p878zl_baseEdge β,p878zk_flat,p878zl_baseEdge β,
    p878zl_diag_admissible A β hA hβA m hm,p878zl_flat_admissible A β hA hβA,
    hd.trans (p878zm_tail_upper A R hA hR m),rfl⟩

theorem p878zm_optimal_cutoff (A β R W δ : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A)
    (hR : 0 < R) (hδ : 0 ≤ δ) (w : ℕ → ℝ) (hw : p878zl_weights W w w)
    (hmw : Antitone w) (m : ℕ) :
    p878zm_optimal A β R w w δ ≤ max (W*(δ*p878zl_gain A β R m)) (2*A*w (m+1)) := by
  unfold p878zm_optimal
  apply csSup_le
  · let a := p878zk_flat
    let b := p878zl_baseEdge β
    have ha := p878zl_flat_admissible A β hA hβA
    have hd : p878zl_dataDist R a b a b = 0 :=
      (p878zl_data_zero_iff A β R hA hβ hR a b a b ha ha).mpr ⟨rfl,fun _ => rfl⟩
    exact ⟨_,a,b,a,b,ha,ha,hd.le.trans hδ,rfl⟩
  · rintro E ⟨a,b,c,d,ha,hc,hd,rfl⟩
    exact (p878zm_monotone_weight_upper A β R W hA hβ hR w a b c d hw hmw ha hc m).trans
      (max_le_max (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (p878zl_gain_nonneg A β R m)) hw.1) le_rfl)

def p878zm_discModulusFor (A β R : ℝ) (w v : ℕ → ℝ) (Ω : ℝ → ℝ) : Prop :=
  Monotone Ω ∧ ∀ a b c d : ℕ → ℝ, p878zl_admissible A β a b →
    p878zl_admissible A β c d →
    p878zl_paramDist w v a b c d ≤ Ω (p878zl_discDist R a b c d)

theorem p878zm_disc_to_taylor (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R)
    (w v : ℕ → ℝ) (Ω : ℝ → ℝ) (h : p878zm_discModulusFor A β R w v Ω) :
    p878zm_modulusFor A β R w v Ω :=
  ⟨h.1,fun a b c d ha hc => (h.2 a b c d ha hc).trans
    (h.1 (p878zl_disc_le_data A β R hA hβ hR a b c d ha hc))⟩

end
end Lanzarini
