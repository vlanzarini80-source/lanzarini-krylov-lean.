import P87_8z_LowOrderAssembly
open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

-- In dimension two the literal coefficient containing a_2 is not defined.
-- Its natural terminal-edge interpretation is zero: the stronger remainder follows.
theorem p878z_two_site_terminal_assembly
    (D : (N : ℕ) → (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ → ℝ)
    (bridge : ∀ (N : ℕ) (a b : Fin N → ℝ) (z : Fin N), z.val=0 → 2≤N → b z≠0 →
      p878z_rawD N a b z =ᶠ[𝓝[≠] 0] D N a b z)
    (eq7 : ∀ (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
      (hz : z.val=0) (hN : 4≤N) (hb : b z≠0) (ha : a ⟨1,by omega⟩=a z),
      (fun t : ℝ => D N a b z t - b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2/36*t^4)
      =O[𝓝[≠] 0] (fun t : ℝ => t^6))
    (a b : Fin 2 → ℝ) (z : Fin 2) (hz : z.val=0) (hb : b z≠0)
    (ha : a ⟨1,by decide⟩=a z) :
    D 2 a b z =O[𝓝[≠] 0] (fun t : ℝ => t^6) := by
  let A : Fin (2+4) → ℝ := p878z_padA a
  let B : Fin (2+4) → ℝ := p878z_padB b
  let Z : Fin (2+4) := Fin.castAdd 4 z
  have hZ : Z.val=0 := hz
  have hB : B Z≠0 := by
    change p878z_padB b (Fin.castAdd 4 z)≠0
    rw [p878z_padB_inside b z (by omega)]
    exact hb
  have hA : A ⟨1,by decide⟩=A Z := by
    change p878z_padA a (Fin.castAdd 4 (⟨1,by decide⟩ : Fin 2))=p878z_padA a (Fin.castAdd 4 z)
    rw [p878z_padA_inside,p878z_padA_inside]
    exact ha
  have hterminal : B ⟨1,by decide⟩=0 := by
    norm_num [B,p878z_padB]
  have hpad := eq7 (2+4) A B Z hZ (by decide) hB hA
  have hh : D (2+4) A B Z =O[𝓝[≠] 0] (fun t : ℝ => t^6) := by
    rw [hterminal] at hpad
    simpa using hpad
  have hp := hh.congr' (bridge (2+4) A B Z hZ (by decide) hB).symm Filter.EventuallyEq.rfl
  change p878z_rawD (2+4) (p878z_padA a) (p878z_padB b) (Fin.castAdd 4 z)
    =O[𝓝[≠] 0] (fun t : ℝ => t^6) at hp
  rw [p878z_rawD_padding 2 4 a b z (by omega)] at hp
  exact hp.congr' (bridge 2 a b z hz (by decide) hb) Filter.EventuallyEq.rfl

#print axioms p878z_two_site_terminal_assembly
end
end Lanzarini
