import P87_8zs_WordExpansion
namespace Lanzarini
noncomputable section
open scoped BigOperators

theorem p878zs_word_append {N : ℕ} (a : Fin N → ℝ) (u v : List (Fin 3)) :
    p878zs_wordProd a (u++v) = p878zs_wordProd a v * p878zs_wordProd a u := by
  induction u with
  | nil => simp [p878zs_wordProd]
  | cons s u ih => simp [p878zs_wordProd,ih,Matrix.mul_assoc]

theorem p878zs_no_stationary_eq {N : ℕ} (a c : Fin N → ℝ) (w : List (Fin 3))
    (h : (2:Fin 3) ∉ w) : p878zs_wordProd a w = p878zs_wordProd c w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hs : s ≠ 2 := by intro he; apply h; simp [he]
    have hw : (2:Fin 3) ∉ w := by intro hw; exact h (List.mem_cons_of_mem _ hw)
    have he : p878zs_step a s=p878zs_step c s := by
      fin_cases s <;> try rfl
      exact False.elim (hs rfl)
    simp [p878zs_wordProd,ih hw,he]

theorem p878zs_flat_stationary_zero {N : ℕ} (w : List (Fin 3)) (h : (2:Fin 3) ∈ w) :
    p878zs_wordProd (fun _ : Fin N => 0) w = 0 := by
  induction w with
  | nil => simp at h
  | cons s w ih =>
    rcases List.mem_cons.mp h with he|hw
    · subst s
      have hz : p878zs_step (fun _ : Fin N => 0) 2=0 := by ext i j; simp [p878zs_step]
      simp [p878zs_wordProd,hz]
    · simp [p878zs_wordProd,ih hw]

theorem p878zs_closed_marked {N : ℕ} (t : ℝ) (m : ℕ) (w : List (Fin 3))
    (z : Fin N) (hz : z.val=0)
    (h : p878zs_wordProd (fun i : Fin N => if i.val=m then t else 0) w z z ≠
       p878zs_wordProd (fun _ : Fin N => 0) w z z) :
    ∃ u v, w=u++2::v ∧ p878zr_displacement u=(m:ℤ) ∧ p878zr_displacement v=-(m:ℤ) := by
  have hw : (2:Fin 3) ∈ w := by
    by_contra hn
    exact h (congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M z z)
      (p878zs_no_stationary_eq _ _ w hn))
  have hflat := p878zs_flat_stationary_zero (N:=N) w hw
  obtain ⟨u,v,he⟩ := List.append_of_mem hw
  have hb : p878zs_wordProd (fun i : Fin N => if i.val=m then t else 0) w z z ≠ 0 := by
    simpa [hflat] using h
  rw [he] at hb
  obtain ⟨hu,hv⟩ := p878zs_mark_split t m u v z z hb
  exact ⟨u,v,he,by simpa [hz] using hu,by simpa [hz] using hv⟩

end
end Lanzarini
