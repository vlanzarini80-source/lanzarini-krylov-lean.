import Originality05_WeightBound
import Originality05_ReflectionCount
namespace Lanzarini.Originality05
open scoped BigOperators

def mountain (p r : ℕ) : ℤ := if r ≤ p then (r : ℤ) else 2*(p : ℤ)-(r : ℤ)

theorem mountain_ascent {p r : ℕ} (hr : r ≤ p) : mountain p r = (r : ℤ) := by simp [mountain, hr]

theorem mountain_descent {p r : ℕ} (hr : p ≤ r) : mountain p r = 2*(p : ℤ)-(r : ℤ) := by
  by_cases hh : r ≤ p
  · have he : r=p := by omega
    subst r
    simp [mountain] <;> omega
  · simp [mountain,hh]

theorem mountain_secondDiff (q r : ℕ) : secondDiff (mountain (q+1)) r = if r=q then -2 else 0 := by
  by_cases he : r=q
  · subst r
    simp only [secondDiff, if_pos rfl]
    rw [mountain_ascent (by omega : q ≤ q+1), mountain_ascent (by omega : q+1 ≤ q+1), mountain_descent (by omega : q+1 ≤ q+2)]
    push_cast
    ring
  · simp only [secondDiff, if_neg he]
    by_cases hr : r<q
    · rw [mountain_ascent (by omega : r ≤ q+1), mountain_ascent (by omega : r+1 ≤ q+1), mountain_ascent (by omega : r+2 ≤ q+1)]
      omega
    · rw [mountain_descent (by omega : q+1 ≤ r), mountain_descent (by omega : q+1 ≤ r+1), mountain_descent (by omega : q+1 ≤ r+2)]
      omega

theorem mountain_signed_pivot (q : ℕ) :
    (-1 : ℤ)^(q+1)*signedSum (2*q+2) (mountain (q+1)) = 2*((2*q).choose q : ℤ) := by
  change (-1 : ℤ)^(q+1)*signedSum (2*q+1+1) (mountain (q+1)) = _
  rw [signedSum_second_difference]
  change (-1 : ℤ)^(q+1)*signedSum (2*q) (secondDiff (mountain (q+1))) = _
  unfold signedSum
  simp_rw [mountain_secondDiff]
  have hsum : (∑ r ∈ Finset.range (2*q+1), (-1:ℤ)^r * ((2*q).choose r : ℤ) * (if r=q then -2 else 0)) =
      (-1:ℤ)^q * ((2*q).choose q : ℤ) * (-2) := by
    rw [Finset.sum_eq_single q]
    · simp
    · intro r hr hrq
      simp [hrq]
    · intro hq
      exfalso
      exact hq (Finset.mem_range.mpr (by omega))
  rw [hsum,pow_succ]
  have hpow : (-1:ℤ)^q * (-1:ℤ)^q = 1 := by rw [← mul_pow]; norm_num
  calc
    _ = 2*((2*q).choose q : ℤ)*((-1:ℤ)^q*(-1:ℤ)^q) := by ring
    _ = _ := by rw [hpow]; ring

theorem mountain_pivot_positive (q : ℕ) : 0 < (-1:ℤ)^(q+1)*signedSum (2*q+2) (mountain (q+1)) := by
  rw [mountain_signed_pivot]
  have h : 0 < (2*q).choose q := Nat.choose_pos (by omega)
  exact_mod_cast Nat.mul_pos (by decide : 0 < 2) h

-- A unit walk cannot gain or lose more than the length of a segment.
theorem unit_walk_segment_bound (h : ℕ → ℤ) (N i k : ℕ) (hk : i+k ≤ N)
    (hu : unitSteps N h) : h (i+k)-h i ≤ (k:ℤ) ∧ h i-h (i+k) ≤ (k:ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (by omega)
    have hstep := hu (i+k) (by omega)
    simp only [Nat.succ_eq_add_one, ← Nat.add_assoc]
    rcases hstep with hstep | hstep <;> constructor <;> omega

-- The only unit walk of length 2p from zero to zero hitting p is the mountain.
theorem unique_mountain_on_range (h : ℕ → ℤ) (p t : ℕ)
    (h0 : h 0=0) (hN : h (2*p)=0) (ht : t ≤ 2*p) (hh : h t=(p:ℤ))
    (hu : unitSteps (2*p) h) : ∀ i≤2*p, h i=mountain p i := by
  have ha := unit_walk_segment_bound h (2*p) 0 t (by omega) hu
  have hb := unit_walk_segment_bound h (2*p) t (2*p-t) (by omega) hu
  have he : t+(2*p-t)=2*p := by omega
  rw [he,hN,hh] at hb
  simp [h0,hh] at ha
  have htEq : t=p := by omega
  subst t
  intro i hi
  by_cases hip : i≤p
  · rw [mountain_ascent hip]
    have h1 := unit_walk_segment_bound h (2*p) 0 i (by omega) hu
    have h2 := unit_walk_segment_bound h (2*p) i (p-i) (by omega) hu
    have he2 : i+(p-i)=p := by omega
    simp [h0] at h1
    rw [he2,hh] at h2
    omega
  · have hpi : p≤i := by omega
    rw [mountain_descent hpi]
    have h1 := unit_walk_segment_bound h (2*p) p (i-p) (by omega) hu
    have h2 := unit_walk_segment_bound h (2*p) i (2*p-i) (by omega) hu
    have e1 : p+(i-p)=i := by omega
    have e2 : i+(2*p-i)=2*p := by omega
    rw [e1,hh] at h1
    rw [e2,hN] at h2
    omega

#print axioms mountain_ascent
#print axioms mountain_descent
#print axioms mountain_secondDiff
#print axioms mountain_signed_pivot
#print axioms mountain_pivot_positive
#print axioms unit_walk_segment_bound
#print axioms unique_mountain_on_range
end Lanzarini.Originality05
