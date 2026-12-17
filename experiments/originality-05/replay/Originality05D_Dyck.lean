import Originality05D_PhysicalSum
import Originality05D_Product
import Originality05C_Monomial
namespace Lanzarini.Originality05D
open Finset
open Originality05C
noncomputable section

def height {M n : ℕ} (w : Fin (n+1) → Fin M) (r : ℕ) : ℕ := (wordAt w r).val

def dyckSet (p M : ℕ) : Finset (Fin (2*p+1) → Fin M) := by
  classical
  exact univ.filter (fun w => height w 0=0 ∧ height w (2*p)=0 ∧ stepUnit (height w) (2*p))

def dyckExp {M : ℕ} (p : ℕ) (w : Fin (2*p+1) → Fin M) (j : Fin p) : ℕ :=
  upCount (height w) (2*p) j.val

def dyckCoeff {M : ℕ} (p : ℕ) (w : Fin (2*p+1) → Fin M) : ℝ :=
  ∑ r ∈ range (2*p+1), (height w r:ℝ)*((-1:ℝ)^(p+r)*((2*p).choose r:ℝ))

theorem dyck_mem {p M : ℕ} (w : Fin (2*p+1) → Fin M) :
    w ∈ dyckSet p M ↔ height w 0=0 ∧ height w (2*p)=0 ∧ stepUnit (height w) (2*p) := by
  classical
  simp [dyckSet]

theorem dyckCoeff_cast {M : ℕ} (p : ℕ) (w : Fin (2*p+1) → Fin M) :
    closedCoeff p w = (dyckCoeff p w:ℂ) := by
  unfold closedCoeff dyckCoeff splitWeight height
  push_cast
  norm_num

theorem jacobi_unit_entry (M : ℕ) (b : ℕ → ℝ) (i j : Fin M)
    (hu : i.val=j.val+1 ∨ j.val=i.val+1) :
    jacobiComplex M (fun _ => 0) (p878_finB M b) i j =
      (b (min i.val j.val+1):ℂ) := by
  have hn : i≠j := by intro h; subst i; omega
  change (algebraMap ℝ ℂ) (jacobiRealEntry (fun _ => 0) (p878_finB M b) i j) = _
  unfold jacobiRealEntry
  rw [if_neg hn]
  rcases hu with h | h
  · have hh : ¬ i.val+1=j.val := by omega
    rw [if_neg hh,if_pos h.symm,min_eq_right (show j.val ≤ i.val by omega)]
    rfl
  · rw [if_pos h.symm,min_eq_left (show i.val ≤ j.val by omega)]
    rfl

theorem jacobi_nonunit_zero (M : ℕ) (b : ℕ → ℝ) (i j : Fin M)
    (hu : ¬ (i.val=j.val+1 ∨ j.val=i.val+1)) :
    jacobiComplex M (fun _ => 0) (p878_finB M b) i j = 0 := by
  by_cases h : i=j
  · subst i
    simp [jacobiComplex,jacobiReal,jacobiRealEntry]
  · have h1 : ¬ i.val+1=j.val := by omega
    have h2 : ¬ j.val+1=i.val := by omega
    simp [jacobiComplex,jacobiReal,jacobiRealEntry,h,h1,h2]

theorem dyck_walk_product {p M : ℕ} (b : ℕ → ℝ) (w : Fin (2*p+1) → Fin M)
    (hw : w∈dyckSet p M) :
    p878y_walkMonomial (jacobiComplex M (fun _ => 0) (p878_finB M b)) (wordAt w) (2*p) =
      (monomial (dyckExp p w) (fun j => b (j.val+1)^2):ℂ) := by
  obtain ⟨h0,hN,hu⟩ := (dyck_mem w).mp hw
  have hbound := dyck_edge_bound (height w) p hu h0 hN
  unfold p878y_walkMonomial monomial dyckExp
  calc
    _ = ∏ r ∈ range (2*p), (b (edgeIndex (height w) r+1):ℂ) := by
      apply prod_congr rfl
      intro r hr
      have hh := hu r (mem_range.mp hr)
      rw [jacobi_unit_entry M b _ _ hh]
      simp [edgeIndex,height,min_comm]
    _ = ∏ j ∈ range p, ((b (j+1):ℂ)^2)^upCount (height w) (2*p) j :=
      closed_edge_product (height w) (2*p) p hu (hN.trans h0.symm) hbound (fun j => (b (j+1):ℂ))
    _ = _ := by
      push_cast
      exact (Fin.prod_univ_eq_prod_range (fun j => ((b (j+1):ℂ)^2)^upCount (height w) (2*p) j) p).symm

theorem guard_zero_outside {p M : ℕ} (b : ℕ → ℝ) (z : Fin M) (hz : z.val=0)
    (w : Fin (2*p+1) → Fin M) (hw : w∉dyckSet p M) :
    closedGuard (jacobiComplex M (fun _ => 0) (p878_finB M b)) z w = 0 := by
  unfold closedGuard
  split
  · rename_i h
    have h0 : height w 0=0 := by simp [height,h.1,hz]
    have hN : height w (2*p)=0 := by simp [height,h.2,hz]
    have hu : ¬ stepUnit (height w) (2*p) := fun hu => hw ((dyck_mem w).mpr ⟨h0,hN,hu⟩)
    unfold stepUnit at hu
    push_neg at hu
    obtain ⟨r,hr,hstep⟩ := hu
    unfold p878y_walkMonomial
    apply prod_eq_zero (mem_range.mpr hr)
    exact jacobi_nonunit_zero M b _ _ (by simpa only [height,not_or] using hstep)
  · rfl

theorem physical_dyck_polynomial (A β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : p878zl_admissible A β p878zk_flat b)
    (p M : ℕ) (z : Fin M) (hz : z.val=0) (hM : 2*p+1<M) :
    iteratedDeriv (2*p) (p878ze_K p878zk_flat b) 0 =
      pathPolynomial (dyckSet p M) (dyckCoeff p) (dyckExp p) (fun j => b (j.val+1)^2) := by
  classical
  rw [physical_closed_sum A β hβ b hb p M z hz hM]
  unfold pathPolynomial
  have he :
    (∑ w : Fin (2*p+1) → Fin M, closedCoeff p w *
      closedGuard (jacobiComplex M (fun _ => 0) (p878_finB M b)) z w) =
    ∑ w ∈ dyckSet p M, ((dyckCoeff p w * monomial (dyckExp p w) (fun j => b (j.val+1)^2):ℝ):ℂ) := by
    calc
      _ = ∑ w ∈ dyckSet p M, closedCoeff p w *
        closedGuard (jacobiComplex M (fun _ => 0) (p878_finB M b)) z w := by
        symm
        apply sum_subset (subset_univ _)
        intro w _ hw
        rw [guard_zero_outside b z hz w hw,mul_zero]
      _ = _ := by
        apply sum_congr rfl
        intro w hw
        obtain ⟨h0,hN,hu⟩ := (dyck_mem w).mp hw
        have h1 : wordAt w 0=z := Fin.ext (by simpa [height,hz] using h0)
        have h2 : wordAt w (2*p)=z := Fin.ext (by simpa [height,hz] using hN)
        simp only [closedGuard,h1,h2,and_self,if_true,dyckCoeff_cast,dyck_walk_product b w hw,Complex.ofReal_mul]
  rw [he,← Complex.ofReal_sum]
  simp

#print axioms dyck_mem
#print axioms dyckCoeff_cast
#print axioms jacobi_unit_entry
#print axioms jacobi_nonunit_zero
#print axioms dyck_walk_product
#print axioms guard_zero_outside
#print axioms physical_dyck_polynomial
end
end Lanzarini.Originality05D
