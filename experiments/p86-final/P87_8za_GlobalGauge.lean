import P87_8za_GlobalGaugeCore
open Filter
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

-- The already constructed unitary groups agree up to the exact scalar
-- phase at all real times, via subdivision of the local operator identity.
theorem p878za_group_gauge_global (a b : ℕ → ℝ) (d C : ℝ)
    (hC : 0 < C) (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (hp : ∀ n, 0 < b (n+1))
    (U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hU0 : ∀ x, U 0 x=x) (hV0 : ∀ x, V 0 x=x)
    (hUadd : ∀ r s x, U (r+s) x=U r (U s x))
    (hVadd : ∀ r s x, V (r+s) x=V r (V s x))
    (hU : ∀ t k, 3*C*|t|<1 → U t (p871_powerL2 a b k)=p873_series a b (t:ℂ) k)
    (hV : ∀ t k, 3*(C+|d|)*|t|<1 →
      V t (p871_powerL2 (fun n => a n+d) b k)=p873_series (fun n => a n+d) b (t:ℂ) k)
    (t : ℝ) (x : p871_L2) : V t x=p878za_phase d t • U t x := by
  let R := 1/(3*(C+|d|))
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨n,hn,hr⟩ := p878v_exists_subdivision R hR t
  let r := t/(n:ℝ)
  have hc : 0 < 3*(C+|d|) := by positivity
  have hr' : 3*(C+|d|)*|r|<1 := by
    have hh := (lt_div_iff₀ hc).mp hr
    nlinarith
  have hlocal := p878za_group_gauge_local a b d C hC ha hb hp U V hU0 hUadd hVadd hU hV r hr'
  have he (k : ℕ) : ∀ y, V ((k:ℝ)*r) y=p878za_phase d ((k:ℝ)*r) • U ((k:ℝ)*r) y := by
    induction k with
    | zero => intro y; simp [hU0,hV0,p878za_phase]
    | succ k ih =>
      intro y
      rw [Nat.cast_succ,add_mul,one_mul,hVadd,hUadd,p878za_phase_add,ih,hlocal]
      rw [map_smul,mul_smul]
  have hnR : (n:ℝ) ≠ 0 := by positivity
  have ht : (n:ℝ)*r=t := by dsimp [r]; field_simp
  rw [←ht]
  exact he n x

-- For the physical observable definitions every weighted moment is
-- gauge-invariant for all real t (no short-time restriction).
theorem p878za_group_gauge_moments (a b : ℕ → ℝ) (d : ℝ)
    (U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hphase : ∀ t x, V t x=p878za_phase d t • U t x) (j : ℕ) :
    p878u_groupMoment (fun n => a n+d) b V j = p878u_groupMoment a b U j := by
  funext t
  have he : p871_powerL2 (fun n => a n+d) b 0 = p871_powerL2 a b 0 := by apply lp.ext; rfl
  have hnorm : ‖p878za_phase d t‖=1 := by
    unfold p878za_phase
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  unfold p878u_groupMoment
  apply tsum_congr
  intro n
  rw [he,hphase]
  change (n:ℝ)^j * ‖p878za_phase d t * U t (p871_powerL2 a b 0) n‖^2 = _
  rw [norm_mul,hnorm,one_mul]

theorem p878za_group_gauge_raw_deficit (a b : ℕ → ℝ) (d : ℝ)
    (U V : ℝ → p871_L2 ≃ₗᵢ[ℂ] p871_L2)
    (hphase : ∀ t x, V t x=p878za_phase d t • U t x) :
    p878u_groupDeficit (fun n => a n+d) b V = p878u_groupDeficit a b U := by
  unfold p878u_groupDeficit
  simp_rw [p878za_group_gauge_moments a b d U V hphase]

#print axioms p878za_group_gauge_global
#print axioms p878za_group_gauge_moments
#print axioms p878za_group_gauge_raw_deficit
end
end Lanzarini
