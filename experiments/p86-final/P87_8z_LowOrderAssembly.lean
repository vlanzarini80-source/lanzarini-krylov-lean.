import P87_8z_LowOrderTransfer
open Filter Asymptotics
open scoped Topology
namespace Lanzarini
noncomputable section

-- General assembly from the original already-certified N>=4 theorems
-- and the already-certified physical bridge. The inputs will be supplied by
-- p91_eq6/p91_eq7 and p87_physical_bridge in the integrated module.
theorem p878z_low_order2_assembly
    (D : (N : ℕ) → (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ → ℝ)
    (bridge : ∀ (N : ℕ) (a b : Fin N → ℝ) (z : Fin N), z.val=0 → 2≤N → b z≠0 →
      p878z_rawD N a b z =ᶠ[𝓝[≠] 0] D N a b z)
    (eq6 : ∀ (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
      (hz : z.val=0) (hN : 4≤N) (hb : b z≠0),
      (fun t : ℝ => D N a b z t - (a ⟨1,by omega⟩-a z)^2/4*t^2)
      =O[𝓝[≠] 0] (fun t : ℝ => t^4))
    (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (hz : z.val=0) (hN : 2≤N) (hb : b z≠0) :
    (fun t : ℝ => D N a b z t - (a ⟨1,by omega⟩-a z)^2/4*t^2)
      =O[𝓝[≠] 0] (fun t : ℝ => t^4) := by
  let A : Fin (N+4) → ℝ := p878z_padA a
  let B : Fin (N+4) → ℝ := p878z_padB b
  let Z : Fin (N+4) := Fin.castAdd 4 z
  have hZ : Z.val=0 := hz
  have hB : B Z≠0 := by
    change p878z_padB b (Fin.castAdd 4 z)≠0
    rw [p878z_padB_inside b z (by omega)]
    exact hb
  have hpad := eq6 (N+4) A B Z hZ (by omega) hB
  have hp : (fun t : ℝ => D (N+4) A B Z t - (A ⟨1,by omega⟩-A Z)^2/4*t^2)
       =ᶠ[𝓝[≠] 0] (fun t : ℝ => p878z_rawD (N+4) A B Z t - (A ⟨1,by omega⟩-A Z)^2/4*t^2) := by
    filter_upwards [(bridge (N+4) A B Z hZ (by omega) hB).symm] with t ht
    rw [ht]
  have hsmall := p878z_eq6_transfer N a b z hz hN (hpad.congr' hp Filter.EventuallyEq.rfl)
  have he : (fun t : ℝ => p878z_rawD N a b z t - (a ⟨1,by omega⟩-a z)^2/4*t^2)
      =ᶠ[𝓝[≠] 0] (fun t : ℝ => D N a b z t - (a ⟨1,by omega⟩-a z)^2/4*t^2) := by
    filter_upwards [bridge N a b z hz hN hb] with t ht
    rw [ht]
  exact hsmall.congr' he Filter.EventuallyEq.rfl

theorem p878z_low_order4_assembly
    (D : (N : ℕ) → (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ → ℝ)
    (bridge : ∀ (N : ℕ) (a b : Fin N → ℝ) (z : Fin N), z.val=0 → 2≤N → b z≠0 →
      p878z_rawD N a b z =ᶠ[𝓝[≠] 0] D N a b z)
    (eq7 : ∀ (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
      (hz : z.val=0) (hN : 4≤N) (hb : b z≠0) (ha : a ⟨1,by omega⟩=a z),
      (fun t : ℝ => D N a b z t - b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2/36*t^4)
      =O[𝓝[≠] 0] (fun t : ℝ => t^6))
    (N : ℕ) (a b : Fin N → ℝ) (z : Fin N) (hz : z.val=0) (hN : 3≤N)
      (hb : b z≠0) (ha : a ⟨1,by omega⟩=a z) :
    (fun t : ℝ => D N a b z t - b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2/36*t^4)
      =O[𝓝[≠] 0] (fun t : ℝ => t^6) := by
  let A : Fin (N+4) → ℝ := p878z_padA a
  let B : Fin (N+4) → ℝ := p878z_padB b
  let Z : Fin (N+4) := Fin.castAdd 4 z
  have hZ : Z.val=0 := hz
  have hB : B Z≠0 := by
    change p878z_padB b (Fin.castAdd 4 z)≠0
    rw [p878z_padB_inside b z (by omega)]
    exact hb
  have hA : A ⟨1,by omega⟩=A Z := by
    change p878z_padA a (Fin.castAdd 4 (⟨1,by omega⟩ : Fin N))=p878z_padA a (Fin.castAdd 4 z)
    rw [p878z_padA_inside,p878z_padA_inside]
    exact ha
  have hpad := eq7 (N+4) A B Z hZ (by omega) hB hA
  have hp : (fun t : ℝ => D (N+4) A B Z t - B ⟨1,by omega⟩^2*(A ⟨2,by omega⟩-A Z)^2/36*t^4)
       =ᶠ[𝓝[≠] 0] (fun t : ℝ => p878z_rawD (N+4) A B Z t -
        B ⟨1,by omega⟩^2*(A ⟨2,by omega⟩-A Z)^2/36*t^4) := by
    filter_upwards [(bridge (N+4) A B Z hZ (by omega) hB).symm] with t ht
    rw [ht]
  have hsmall := p878z_eq7_transfer N a b z hz hN (hpad.congr' hp Filter.EventuallyEq.rfl)
  have he : (fun t : ℝ => p878z_rawD N a b z t - b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2/36*t^4)
      =ᶠ[𝓝[≠] 0] (fun t : ℝ => D N a b z t - b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2/36*t^4) := by
    filter_upwards [bridge N a b z hz (by omega) hb] with t ht
    rw [ht]
  exact hsmall.congr' he Filter.EventuallyEq.rfl

#print axioms p878z_low_order2_assembly
#print axioms p878z_low_order4_assembly
end
end Lanzarini
