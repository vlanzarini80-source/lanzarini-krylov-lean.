import P87_8zl_DiscCore
import P87_8zl_Necessity
namespace Lanzarini
noncomputable section
open scoped Topology BigOperators
open Filter

-- The two entire differences are extensions of the semi-infinite
-- physical real germs, by the already certified Proposition 10.1 bridge.
theorem p878zl_disc_physical (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (t : ℝ) (ht : 3*A*|t| < 1) :
    p878zk_holo (p878zl_dataK a b c d) (t:ℂ) = ((p878ze_K a b t-p878ze_K c d t:ℝ):ℂ) ∧
    p878zk_holo (p878zl_dataQ a b c d) (t:ℂ) = ((p878ze_Q a b t-p878ze_Q c d t:ℝ):ℂ) := by
  have hA0 : 0 < A := by linarith
  obtain ⟨hk,hq⟩ := p878ze_KQ_hasSum a b A hA0
    (p878zl_growth A hA0.le a ha.2.1) (p878zl_growth A hA0.le b (p878zl_edge_abs A β hβ a b ha)) t
    (by simpa [Complex.norm_real,Real.norm_eq_abs] using ht)
  obtain ⟨hk',hq'⟩ := p878ze_KQ_hasSum c d A hA0
    (p878zl_growth A hA0.le c hc.2.1) (p878zl_growth A hA0.le d (p878zl_edge_abs A β hβ c d hc)) t
    (by simpa [Complex.norm_real,Real.norm_eq_abs] using ht)
  constructor
  · have hs := Complex.ofRealCLM.hasSum (hk.sub hk')
    simpa only [p878zk_holo,p878zl_dataK,sub_mul,Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow] using hs.tsum_eq
  · have hs := Complex.ofRealCLM.hasSum (hq.sub hq')
    simpa only [p878zk_holo,p878zl_dataQ,sub_mul,Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow] using hs.tsum_eq

def p878zl_discDist (R : ℝ) (a b c d : ℕ → ℝ) : ℝ :=
  sSup (Set.range (fun z : {z : ℂ // ‖z‖ ≤ R} =>
    ‖p878zk_holo (p878zl_dataK a b c d) z.val‖+‖p878zk_holo (p878zl_dataQ a b c d) z.val‖))

theorem p878zl_disc_point_le (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖p878zk_holo (p878zl_dataK a b c d) z‖+‖p878zk_holo (p878zl_dataQ a b c d) z‖ ≤
      p878zl_dataDist R a b c d := by
  obtain ⟨hK,hQ⟩ := p878zl_channel_summable A β hA hβ a b c d ha hc
  have hk := p878zl_holo_le _ hK R hR z hz
  have hq := p878zl_holo_le _ hQ R hR z hz
  have hh := add_le_add hk hq
  rw [←(hK R hR).tsum_add (hQ R hR)] at hh
  simpa only [p878zl_dataDist,p878zl_dataTerm,add_mul] using hh

theorem p878zl_disc_bdd (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    BddAbove (Set.range (fun z : {z : ℂ // ‖z‖ ≤ R} =>
      ‖p878zk_holo (p878zl_dataK a b c d) z.val‖+‖p878zk_holo (p878zl_dataQ a b c d) z.val‖)) := by
  refine ⟨p878zl_dataDist R a b c d,?_⟩
  rintro _ ⟨z,rfl⟩
  exact p878zl_disc_point_le A β R hA hβ hR a b c d ha hc z.val z.property

theorem p878zl_disc_le_data (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    p878zl_discDist R a b c d ≤ p878zl_dataDist R a b c d := by
  unfold p878zl_discDist
  let z : {z : ℂ // ‖z‖ ≤ R} := ⟨0,by simpa using hR⟩
  letI : Nonempty {z : ℂ // ‖z‖ ≤ R} := ⟨z⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  exact p878zl_disc_point_le A β R hA hβ hR a b c d ha hc z.val z.property

theorem p878zl_disc_cell (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (n : ℕ) :
    |p878zl_dataK a b c d n| *R^n ≤ p878zl_discDist R a b c d ∧
    |p878zl_dataQ a b c d n| *R^n ≤ p878zl_discDist R a b c d := by
  have hh (z : ℂ) (hz : ‖z‖ ≤ R) :
      ‖p878zk_holo (p878zl_dataK a b c d) z‖+‖p878zk_holo (p878zl_dataQ a b c d) z‖ ≤
        p878zl_discDist R a b c d :=
    le_csSup (p878zl_disc_bdd A β R hA hβ hR.le a b c d ha hc) ⟨⟨z,hz⟩,rfl⟩
  have h0 : 0 ≤ p878zl_discDist R a b c d :=
    (by positivity : 0 ≤ ‖p878zk_holo (p878zl_dataK a b c d) 0‖+‖p878zk_holo (p878zl_dataQ a b c d) 0‖).trans
      (hh 0 (by simpa using hR.le))
  obtain ⟨hK,hQ⟩ := p878zl_channel_summable A β hA hβ a b c d ha hc
  exact ⟨p878zl_cauchy_cell _ hK R _ hR h0 (fun z hz => (le_add_of_nonneg_right (norm_nonneg _)).trans (hh z hz)) n,
    p878zl_cauchy_cell _ hQ R _ hR h0 (fun z hz => (le_add_of_nonneg_left (norm_nonneg _)).trans (hh z hz)) n⟩

theorem p878zl_data_half_le_disc (A β R : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 < R)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) :
    p878zl_dataDist (R/2) a b c d ≤ 4*p878zl_discDist R a b c d := by
  let D := p878zl_discDist R a b c d
  have hs : Summable (fun n : ℕ => (1/2:ℝ)^n) := summable_geometric_of_norm_lt_one (by norm_num)
  have he : ∑' n : ℕ, (1/2:ℝ)^n = 2 := by rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)]; norm_num
  have hterm (n : ℕ) : p878zl_dataTerm (R/2) a b c d n ≤ (2*D)*(1/2:ℝ)^n := by
    obtain ⟨hk,hq⟩ := p878zl_disc_cell A β R hA hβ hR a b c d ha hc n
    have hh := add_le_add hk hq
    unfold p878zl_dataTerm
    rw [show R/2=R*(1/2) by ring,mul_pow,←mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by positivity)
  have hh := (p878zl_data_summable A β (R/2) hA hβ (by positivity) a b c d ha hc).tsum_le_tsum hterm (hs.mul_left (2*D))
  rw [tsum_mul_left,he] at hh
  unfold p878zl_dataDist
  dsimp [D] at hh
  linarith

def p878zl_uniform_inverse_disc (A β R : ℝ) (w v : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a b c d : ℕ → ℝ, p878zl_admissible A β a b → p878zl_admissible A β c d →
      p878zl_discDist R a b c d < δ → p878zl_paramDist w v a b c d < ε

theorem p878zl_disc_classification (A β R W : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hβA : β ≤ A) (hR : 0 < R)
    (w v : ℕ → ℝ) (hw : p878zl_weights W w v) :
    p878zl_uniform_inverse_disc A β R w v ↔
      Tendsto w atTop (𝓝 0) ∧ (β=A ∨ Tendsto v atTop (𝓝 0)) := by
  constructor
  · intro h
    apply (p878zl_uniform_classification A β R W hA hβ hβA hR w v hw).mp
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := h ε hε
    exact ⟨δ,hδ,fun a b c d ha hc hd => hh a b c d ha hc ((p878zl_disc_le_data A β R hA hβ hR.le a b c d ha hc).trans_lt hd)⟩
  · intro h
    have hu := (p878zl_uniform_classification A β (R/2) W hA hβ hβA (by positivity) w v hw).mpr h
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := hu ε hε
    refine ⟨δ/4,by positivity,?_⟩
    intro a b c d ha hc hd
    apply hh a b c d ha hc
    have h := p878zl_data_half_le_disc A β R hA hβ hR a b c d ha hc
    linarith

#print axioms p878zl_disc_physical
#print axioms p878zl_disc_point_le
#print axioms p878zl_disc_bdd
#print axioms p878zl_disc_le_data
#print axioms p878zl_disc_cell
#print axioms p878zl_data_half_le_disc
#print axioms p878zl_disc_classification
end
end Lanzarini
