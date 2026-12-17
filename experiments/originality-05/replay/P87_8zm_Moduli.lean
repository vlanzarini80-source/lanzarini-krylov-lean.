import P87_8zm_Tail
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology
open Filter

def p878zm_poly (p : ℕ) (n : ℕ) : ℝ := 1/((n:ℝ)+1)^p
def p878zm_geom (q : ℝ) (n : ℕ) : ℝ := q^n
def p878zm_fact (p : ℝ) (n : ℕ) : ℝ := 1/(n.factorial:ℝ)^p

def p878zm_modulusFor (A β R : ℝ) (w v : ℕ → ℝ) (Ω : ℝ → ℝ) : Prop :=
  Monotone Ω ∧ ∀ a b c d : ℕ → ℝ, p878zl_admissible A β a b →
    p878zl_admissible A β c d →
    p878zl_paramDist w v a b c d ≤ Ω (p878zl_dataDist R a b c d)

theorem p878zm_diag_lower (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) (Ω : ℝ → ℝ)
    (hΩ : p878zm_modulusFor A β R w v Ω) (m : ℕ) (hm : 1 ≤ m) :
    w m ≤ Ω (p878zm_tailBound A R m) := by
  obtain ⟨hd,hp⟩ := p878zl_diag_modulus_lower A β R W hA hβ hβA hR w v hw m hm
  exact hp.trans ((hΩ.2 _ _ _ _ (p878zl_diag_admissible A β hA hβA m hm)
    (p878zl_flat_admissible A β hA hβA)).trans (hΩ.1 (hd.trans (p878zm_tail_upper A R hA hR m))))

theorem p878zm_edge_lower (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 ≤ R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) (Ω : ℝ → ℝ)
    (hΩ : p878zm_modulusFor A β R w v Ω) (m : ℕ) :
    v m*(A-β) ≤ Ω (p878zm_tailBound A R m) := by
  obtain ⟨hd,hp⟩ := p878zl_edge_modulus_lower A β R W hA hβ hβA hR w v hw m
  exact hp.trans ((hΩ.2 _ _ _ _ (p878zl_edge_admissible A β hA hβA m)
    (p878zl_flat_admissible A β hA hβA)).trans (hΩ.1 (hd.trans (p878zm_tail_upper A R hA hR m))))

theorem p878zm_poly_weights (p : ℕ) : p878zl_weights 1 (p878zm_poly p) (p878zm_poly p) := by
  have hh (n : ℕ) : 0 < p878zm_poly p n ∧ p878zm_poly p n ≤ 1 := by
    unfold p878zm_poly
    refine ⟨by positivity,?_⟩
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n:ℝ)+1) : 1 ≤ ((n:ℝ)+1)^p))
  exact ⟨by norm_num,hh,hh⟩

theorem p878zm_geom_weights (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    p878zl_weights 1 (p878zm_geom q) (p878zm_geom q) :=
  ⟨by norm_num,fun _ => ⟨by unfold p878zm_geom; positivity,pow_le_one₀ hq.le hq1⟩,
    fun _ => ⟨by unfold p878zm_geom; positivity,pow_le_one₀ hq.le hq1⟩⟩

theorem p878zm_fact_weights (p : ℝ) (hp : 0 ≤ p) : p878zl_weights 1 (p878zm_fact p) (p878zm_fact p) := by
  have hh (n : ℕ) : 0 < p878zm_fact p n ∧ p878zm_fact p n ≤ 1 := by
    have hn : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
    unfold p878zm_fact
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hn hp
    rw [Real.one_rpow] at h
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by simpa using h)⟩
  exact ⟨by norm_num,hh,hh⟩

theorem p878zm_poly_antitone (p : ℕ) : Antitone (p878zm_poly p) := by
  intro n m h
  unfold p878zm_poly
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1) _

theorem p878zm_geom_antitone (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : Antitone (p878zm_geom q) := by
  intro n m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold p878zm_geom
  rw [pow_add]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq1 : q^k ≤ 1) (pow_nonneg hq n)

theorem p878zm_fact_antitone (p : ℝ) (hp : 0 ≤ p) : Antitone (p878zm_fact p) := by
  intro n m h
  unfold p878zm_fact
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.factorial_le h) hp)

-- Gains at the actual depth, not the coarser common cutoff gain.
theorem p878zm_weighted_envelope (A β R W E : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (w v a b c d : ℕ → ℝ) (hw : p878zl_weights W w v)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (hdiag : ∀ n, w n * min (2*A) (p878zl_dataDist R a b c d*p878zl_gain A β R n) ≤ E)
    (hedge : ∀ n, v n * min (2*A) (p878zl_dataDist R a b c d*p878zl_gain A β R n) ≤ E) :
    p878zl_paramDist w v a b c d ≤ E := by
  apply (p878zl_param_le_iff A β W hA hβ w v a b c d hw ha hc E).mpr
  constructor
  · intro n
    have hb := le_min (p878zl_parameter_bounds A β hβ a b c d ha hc n).1
      ((p878zl_prefix_bound A β R hA hβ hR a b c d ha hc n).1 n le_rfl)
    exact (mul_le_mul_of_nonneg_left hb (hw.2.1 n).1.le).trans (hdiag n)
  · intro n
    have hb := le_min (p878zl_parameter_bounds A β hβ a b c d ha hc n).2
      ((p878zl_prefix_bound A β R hA hβ hR a b c d ha hc n).2 n le_rfl)
    exact (mul_le_mul_of_nonneg_left hb (hw.2.2 n).1.le).trans (hedge n)

theorem p878zm_monotone_weight_upper (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (w a b c d : ℕ → ℝ) (hw : p878zl_weights W w w) (hmw : Antitone w)
    (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (m : ℕ) :
    p878zl_paramDist w w a b c d ≤
    max (W*(p878zl_dataDist R a b c d*p878zl_gain A β R m)) (2*A*w (m+1)) :=
  p878zl_split_bound A β R W (w (m+1)) hA hβ hR (hw.2.1 _).1.le w w a b c d hw ha hc m
    (fun n hn => hmw (by omega)) (Or.inr (fun n hn => hmw (by omega)))

end
end Lanzarini
