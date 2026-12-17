import P87_8zr_FiniteLocal
namespace Lanzarini
noncomputable section
open scoped BigOperators

-- A cut of size r+2 for the coefficient of degree r. The diagonal is
-- exactly the unit-edge, single physical bump of amplitude t at m.
def p878zr_bumpTerm (t R : ℝ) (m r : ℕ) : ℝ :=
  let z : Fin (r+2) := ⟨0,by omega⟩
  let a : Fin (r+2) → ℝ := fun i => if i.val=m then t else 0
  let c : Fin (r+2) → ℝ := fun _ => 0
  let b : Fin (r+2) → ℝ := fun _ => 1
  (|p878zr_Kcoeff (r+2) a b z r-p878zr_Kcoeff (r+2) c b z r|+
   |p878zr_Qcoeff (r+2) a b z r-p878zr_Qcoeff (r+2) c b z r|)*R^r

theorem p878zr_bump_nonneg (t R : ℝ) (hR : 0 ≤ R) (m r : ℕ) :
    0 ≤ p878zr_bumpTerm t R m r := by
  unfold p878zr_bumpTerm
  positivity

theorem p878zr_bump_zero (t R : ℝ) (m r : ℕ) (hr : r < 2*m) :
    p878zr_bumpTerm t R m r=0 := by
  dsimp [p878zr_bumpTerm]
  have ha (i : Fin (r+2)) (hi : i.val < m) : (if i.val=m then t else 0)=0 := by
    simp [show i.val≠m by omega]
  rw [p878zr_K_local _ _ _ m r ha _ rfl (by omega),
      p878zr_Q_local _ _ _ m r ha _ rfl hr]
  simp

theorem p878zr_bump_bound (t R : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 0 ≤ R)
    (m r : ℕ) : p878zr_bumpTerm t R m r ≤
      4*((r:ℝ)+1)^2*((2*(2+t)*R)^r/(r.factorial:ℝ)) := by
  let z : Fin (r+2) := ⟨0,by omega⟩
  let a : Fin (r+2) → ℝ := fun i => if i.val=m then t else 0
  let c : Fin (r+2) → ℝ := fun _ => 0
  let b : Fin (r+2) → ℝ := fun _ => 1
  have ha (i : Fin (r+2)) : |a i| ≤ t := by
    by_cases h : i.val=m <;> simp [a,h,abs_of_nonneg ht,ht]
  have hc : ∀ i, |c i| ≤ t := fun i => by simp [c,ht]
  have hb : ∀ i, |b i| ≤ 1 := fun i => by simp [b]
  have hk := p878zr_K_coeff_bound a b t ht ht1 ha hb z rfl r
  have hq := p878zr_Q_coeff_bound a b t ht ht1 ha hb z rfl r
  have hk' := p878zr_K_coeff_bound c b t ht ht1 hc hb z rfl r
  have hq' := p878zr_Q_coeff_bound c b t ht ht1 hc hb z rfl r
  have hkD := abs_sub_le (p878zr_Kcoeff (r+2) a b z r) 0 (p878zr_Kcoeff (r+2) c b z r)
  have hqD := abs_sub_le (p878zr_Qcoeff (r+2) a b z r) 0 (p878zr_Qcoeff (r+2) c b z r)
  simp only [sub_zero,zero_sub,abs_neg] at hkD hqD
  have hr : (r:ℝ) ≤ ((r:ℝ)+1)^2 := by nlinarith [sq_nonneg (r:ℝ),show 0 ≤ (r:ℝ) by positivity]
  change (|p878zr_Kcoeff _ a b z r-p878zr_Kcoeff _ c b z r|+
     |p878zr_Qcoeff _ a b z r-p878zr_Qcoeff _ c b z r|)*R^r ≤ _
  calc
    _ ≤ (4*((r:ℝ)*(2*(2+t))^r/(r.factorial:ℝ)))*R^r := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ _ := by
      rw [show (2*(2+t)*R)^r = (2*(2+t))^r*R^r by rw [mul_pow]]
      calc
        _ = 4*(r:ℝ)*((2*(2+t))^r*R^r/(r.factorial:ℝ)) := by ring
        _ ≤ _ := by gcongr

def p878zr_bumpDist (t R : ℝ) (m : ℕ) : ℝ :=
  ∑' r : ℕ, p878zr_bumpTerm t R m r

end
end Lanzarini
