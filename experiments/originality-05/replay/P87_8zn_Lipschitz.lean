import P87_8zm_Holder
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology
open Filter
theorem p878zn_semi_lipschitz (A β : ℝ) (hA : 1 ≤ A) (hβ : 0 < β)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d) (δ : ℝ) (hδ : 0 ≤ δ) (had : ∀ n, |a n-c n| ≤ δ) (hbd : ∀ n, |b n-d n| ≤ δ) (r : ℕ) :
    |p878zl_dataK a b c d r| ≤ p878zi_FK A r*δ ∧
    |p878zl_dataQ a b c d r| ≤ p878zi_FQ A r*δ := by
  let M := r+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a' : Fin M → ℝ := fun i => a i.val
  let c' : Fin M → ℝ := fun i => c i.val
  let b' := p878_finB M b
  let d' := p878_finB M d
  have hba := p878zl_edge_abs A β hβ a b ha
  have hda := p878zl_edge_abs A β hβ c d hc
  have hae (i : Fin M) : |a' i-c' i| ≤ δ := had i.val
  have hbe (i : Fin M) : |b' i-d' i| ≤ δ := hbd (i.val+1)
  obtain ⟨hk,hq⟩ := p878zl_cut A β hA hβ a b ha M z rfl r (by dsimp [M]; omega)
  obtain ⟨hk',hq'⟩ := p878zl_cut A β hA hβ c d hc M z rfl r (by dsimp [M]; omega)
  unfold p878zl_dataK p878zl_dataQ
  rw [hk,hk',hq,hq']
  exact ⟨p878zi_K_factorial_lipschitz a' c' b' d' A δ hA hδ (fun i => ha.2.1 i.val) (fun i => hc.2.1 i.val)
      (fun i => hba (i.val+1)) (fun i => hda (i.val+1)) hae hbe z rfl r,
    p878zi_Q_factorial_lipschitz a' c' b' d' A δ hA hδ (fun i => ha.2.1 i.val) (fun i => hc.2.1 i.val)
      (fun i => hba (i.val+1)) (fun i => hda (i.val+1)) hae hbe z rfl r⟩


theorem p878zn_term_lipschitz (A β R δ : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (had : ∀ n, |a n-c n| ≤ δ) (hbd : ∀ n, |b n-d n| ≤ δ) (r : ℕ) :
    p878zl_dataTerm R a b c d r ≤ δ*((1+A)*((24*A*R)^r/(r.factorial:ℝ))) := by
  obtain ⟨hk,hq⟩ := p878zn_semi_lipschitz A β hA hβ a b c d ha hc δ hδ had hbd r
  have hr : ((r:ℝ)+1) ≤ (2:ℝ)^r := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=r))
  have hr0 : (r:ℝ) ≤ (2:ℝ)^r := by linarith
  have hK : (r:ℝ)^2 ≤ ((2:ℝ)^r)^2 := by gcongr
  have hQ : (r:ℝ)*((r+1:ℕ):ℝ) ≤ ((2:ℝ)^r)^2 := by
    rw [pow_two]; push_cast; gcongr
  unfold p878zl_dataTerm
  calc
    _ ≤ (p878zi_FK A r*δ+p878zi_FQ A r*δ)*R^r := mul_le_mul_of_nonneg_right (add_le_add hk hq) (by positivity)
    _ = ((2:ℝ)^r/(r.factorial:ℝ)*((r:ℝ)^2+(r:ℝ)*((r+1:ℕ):ℝ)*A)*(3*A)^r)*δ*R^r := by unfold p878zi_FK p878zi_FQ; ring
    _ ≤ ((2:ℝ)^r/(r.factorial:ℝ)*(((2:ℝ)^r)^2+((2:ℝ)^r)^2*A)*(3*A)^r)*δ*R^r := by gcongr
    _ = _ := by
      rw [show (24*A*R)^r = (2:ℝ)^r*((2:ℝ)^r)^2*(3*A)^r*R^r by
        rw [←pow_mul, Nat.mul_comm r 2, pow_mul, ←mul_pow, ←mul_pow, ←mul_pow]; congr 1; ring]
      ring
theorem p878zn_data_lipschitz (A β R δ : ℝ) (hA : 1 ≤ A) (hβ : 0 < β) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (a b c d : ℕ → ℝ) (ha : p878zl_admissible A β a b) (hc : p878zl_admissible A β c d)
    (had : ∀ n, |a n-c n| ≤ δ) (hbd : ∀ n, |b n-d n| ≤ δ) :
    p878zl_dataDist R a b c d ≤ δ*((1+A)*p878zm_expSum (24*A*R)) := by
  have hs := p878zl_data_summable A β R hA hβ hR a b c d ha hc
  have hh := hs.tsum_le_tsum (p878zn_term_lipschitz A β R δ hA hβ hR hδ a b c d ha hc had hbd)
    (((Real.summable_pow_div_factorial (24*A*R)).mul_left (1+A)).mul_left δ)
  rw [tsum_mul_left,tsum_mul_left] at hh
  exact hh
end
end Lanzarini
