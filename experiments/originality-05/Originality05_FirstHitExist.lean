import Originality05_Reflection
import Mathlib.Data.Nat.Find
namespace Lanzarini.Originality05

-- Integer intermediate value for walks with upward increment at most one.
theorem integer_walk_hits (h : ℕ → ℤ) (N : ℕ) (j : ℤ)
    (h0 : h 0 ≤ j) (hN : j ≤ h N)
    (hstep : ∀ i < N, h (i+1) ≤ h i + 1) : ∃ t ≤ N, h t = j := by
  induction N with
  | zero => exact ⟨0, by omega, by omega⟩
  | succ N ih =>
    by_cases hj : j ≤ h N
    · obtain ⟨t, ht, he⟩ := ih hj (fun i hi => hstep i (by omega))
      exact ⟨t, by omega, he⟩
    · have hlast := hstep N (by omega)
      exact ⟨N+1, by omega, by omega⟩

theorem firstHit_exists_bounded (h : ℕ → ℤ) (N : ℕ) (j : ℤ)
    (h0 : h 0 ≤ j) (hN : j ≤ h N)
    (hstep : ∀ i < N, h (i+1) ≤ h i + 1) : ∃ t ≤ N, firstHit h j t := by
  obtain ⟨u, hu, he⟩ := integer_walk_hits h N j h0 hN hstep
  let P : ℕ → Prop := fun i => h i = j
  have hex : ∃ t, P t := ⟨u, he⟩
  let t := Nat.find hex
  have htu : t ≤ u := Nat.find_min' hex he
  refine ⟨t, by omega, Nat.find_spec hex, ?_⟩
  intro i hi hiEq
  have hti : t ≤ i := Nat.find_min' hex hiEq
  omega

theorem firstHit_earlier_below {h : ℕ → ℤ} {j : ℤ} {t : ℕ}
    (h0 : h 0 ≤ j) (ht : firstHit h j t)
    (hs : ∀ i < t, h (i+1) ≤ h i+1) (i : ℕ) (hi : i < t) : h i < j := by
  by_contra hn
  have hi' : j ≤ h i := by omega
  obtain ⟨u, hu, he⟩ := integer_walk_hits h i j h0 hi' (fun r hr => hs r (by omega))
  exact ht.2 u (by omega) he

theorem firstHit_up_crossing {h : ℕ → ℤ} {j : ℤ} {t : ℕ}
    (h0 : h 0 = 0) (hj : 0 < j) (ht : firstHit h j t)
    (hs : ∀ i < t, h (i+1) ≤ h i+1) : 0 < t ∧ h (t-1) = j-1 := by
  have htp : 0 < t := by
    by_contra hn
    have he : t = 0 := by omega
    have hh := ht.1
    rw [he, h0] at hh
    omega
  have hb := firstHit_earlier_below (by omega : h 0 ≤ j) ht hs (t-1) (by omega)
  have he : t-1+1 = t := by omega
  have hlast := hs (t-1) (by omega)
  rw [he, ht.1] at hlast
  exact ⟨htp, by omega⟩

#print axioms integer_walk_hits
#print axioms firstHit_exists_bounded
#print axioms firstHit_earlier_below
#print axioms firstHit_up_crossing
end Lanzarini.Originality05
