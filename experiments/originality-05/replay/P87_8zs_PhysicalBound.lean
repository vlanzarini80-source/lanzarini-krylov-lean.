import P87_8zs_PhysicalSplit
import P87_8zr_WalkCritical
namespace Lanzarini
noncomputable section
open scoped BigOperators Topology

def p878zs_count (m n : ℕ) : ℝ := (n.choose (2*m+1):ℝ)*3^(n-(2*m+1))

theorem p878zs_count_mono (m n : ℕ) : p878zs_count m n ≤ p878zs_count m (n+1) := by
  unfold p878zs_count
  gcongr <;> try omega
  all_goals first | exact Nat.choose_le_choose _ (by omega) | norm_num

def p878zs_weighted_diff {N : ℕ} (a c : Fin N → ℝ) (k l : ℕ) (z : Fin N) :=
  p878zs_weightedPower a k l (fun i => (i.val:ℂ)) z -
    p878zs_weightedPower c k l (fun i => (i.val:ℂ)) z

theorem p878zs_weighted_diff_bound {N : ℕ} (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (m k l : ℕ)
    (z : Fin N) (hz : z.val=0) :
    ‖p878zs_weighted_diff (fun i : Fin N => if i.val=m then t else 0) (fun _ => 0) k l z‖ ≤
      ((N-1:ℕ):ℝ)*p878zs_count m (k+l) := by
  have hw (i : Fin N) : ‖(i.val:ℂ)‖ ≤ ((N-1:ℕ):ℝ) := by
    rw [Complex.norm_natCast]
    exact_mod_cast (show i.val ≤ N-1 by omega)
  simpa [p878zs_weighted_diff,p878zs_count,mul_assoc] using
    p878zs_weighted_bound t ht ht1 m k l (fun i : Fin N => (i.val:ℂ)) z hz ((N-1:ℕ):ℝ) (by positivity) hw

theorem p878zs_K_bound {N : ℕ} (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (m r : ℕ)
    (z : Fin N) (hz : z.val=0) :
    |p878zr_Kcoeff N (fun i : Fin N => if i.val=m then t else 0) (fun _ => 1) z r -
       p878zr_Kcoeff N (fun _ => 0) (fun _ => 1) z r| ≤
      ((N-1:ℕ):ℝ)*p878zs_count m (r+1)*((2:ℝ)^r/(r.factorial:ℝ)) := by
  let a : Fin N → ℝ := fun i => if i.val=m then t else 0
  let c : Fin N → ℝ := fun _ => 0
  let d : ℝ := ((N-1:ℕ):ℝ)*p878zs_count m (r+1)
  change |p878zr_Kcoeff N a (fun _ => 1) z r - p878zr_Kcoeff N c (fun _ => 1) z r| ≤ _
  rw [p878zs_K_split,p878zs_K_split,←Complex.sub_re,←Finset.sum_sub_distrib]
  calc
    _ ≤ ‖∑ k ∈ Finset.range (r+1), (p878zr_phase k (r-k) *
       p878zs_weightedPower a (r-k) k (fun i => (i.val:ℂ)) z -
       p878zr_phase k (r-k) * p878zs_weightedPower c (r-k) k (fun i => (i.val:ℂ)) z)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖p878zr_phase k (r-k) *
       p878zs_weighted_diff a c (r-k) k z‖ := by
      simpa only [p878zs_weighted_diff,mul_sub] using norm_sum_le (Finset.range (r+1)) (fun k => p878zr_phase k (r-k) * p878zs_weighted_diff a c (r-k) k z)
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖p878zr_phase k (r-k)‖ * d := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hh := p878zs_weighted_diff_bound t ht ht1 m (r-k) k z hz
      rw [show r-k+k=r by have := Finset.mem_range.mp hk; omega] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (p878zs_count_mono m r) (by positivity))
    _ = ((N-1:ℕ):ℝ)*p878zs_count m (r+1)*((2:ℝ)^r/(r.factorial:ℝ)) := by rw [←Finset.sum_mul,p878zr_phase_sum]; dsimp [d]; ring

theorem p878zs_Q_bound {N : ℕ} (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (m r : ℕ)
    (z : Fin N) (hz : z.val=0) :
    |p878zr_Qcoeff N (fun i : Fin N => if i.val=m then t else 0) (fun _ => 1) z r -
       p878zr_Qcoeff N (fun _ => 0) (fun _ => 1) z r| ≤
      ((N-1:ℕ):ℝ)*p878zs_count m (r+1)*((2:ℝ)^r/(r.factorial:ℝ)) := by
  let a : Fin N → ℝ := fun i => if i.val=m then t else 0
  let c : Fin N → ℝ := fun _ => 0
  let W : Fin N → ℂ := fun i => (i.val:ℂ)
  let d : ℝ := ((N-1:ℕ):ℝ)*p878zs_count m (r+1)
  let f (k : ℕ) (a : Fin N → ℝ) := p878zr_phase k (r-k) *
        (p878zs_weightedPower a (r-k+1) k W z + p878zs_weightedPower a (r-k) (k+1) W z) / 2
  change |p878zr_Qcoeff N a (fun _ => 1) z r - p878zr_Qcoeff N c (fun _ => 1) z r| ≤ _
  rw [p878zs_Q_split,p878zs_Q_split]
  change |-(∑ k ∈ Finset.range (r+1), f k a).re - -(∑ k ∈ Finset.range (r+1), f k c).re| ≤ _
  rw [show -(∑ k ∈ Finset.range (r+1), f k a).re - -(∑ k ∈ Finset.range (r+1), f k c).re =
    -((∑ k ∈ Finset.range (r+1), f k a)-(∑ k ∈ Finset.range (r+1), f k c)).re by rw [Complex.sub_re]; ring,
    abs_neg,←Finset.sum_sub_distrib]
  calc
    _ ≤ ‖∑ k ∈ Finset.range (r+1), (f k a - f k c)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖f k a - f k c‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (r+1), ‖p878zr_phase k (r-k)‖ * d := by
      apply Finset.sum_le_sum
      intro k hk
      have hh1 := p878zs_weighted_diff_bound t ht ht1 m (r-k+1) k z hz
      have hh2 := p878zs_weighted_diff_bound t ht ht1 m (r-k) (k+1) z hz
      have hkr := Finset.mem_range.mp hk
      rw [show r-k+1+k=r+1 by omega] at hh1
      rw [show r-k+(k+1)=r+1 by omega] at hh2
      have he : f k a - f k c = p878zr_phase k (r-k) *
        (p878zs_weighted_diff a c (r-k+1) k z+p878zs_weighted_diff a c (r-k) (k+1) z)/2 := by
        dsimp [f,p878zs_weighted_diff,W]
        ring
      rw [he,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
      have hsum : ‖p878zs_weighted_diff a c (r-k+1) k z + p878zs_weighted_diff a c (r-k) (k+1) z‖ ≤ 2*d :=
        (norm_add_le _ _).trans (by dsimp [d]; linarith)
      calc
        _ ≤ ‖p878zr_phase k (r-k)‖*(2*d)/2 := by gcongr
        _ = _ := by ring
    _ = ((N-1:ℕ):ℝ)*p878zs_count m (r+1)*((2:ℝ)^r/(r.factorial:ℝ)) := by rw [←Finset.sum_mul,p878zr_phase_sum]; dsimp [d]; ring

theorem p878zs_hpath (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (R : ℝ) (hR : 0 ≤ R) (m s : ℕ) :
    p878zr_bumpTerm t R m (2*m+s) ≤ p878zr_walkBound R m s := by
  let r := 2*m+s
  let z : Fin (r+2) := ⟨0,by omega⟩
  have hk := p878zs_K_bound t ht ht1 m r z rfl
  have hq := p878zs_Q_bound t ht ht1 m r z rfl
  unfold p878zr_bumpTerm p878zr_walkBound
  change (_+_)*R^r ≤ _
  have h : (|p878zr_Kcoeff (r+2) (fun i => if i.val=m then t else 0) (fun _ => 1) z r-
      p878zr_Kcoeff (r+2) (fun _ => 0) (fun _ => 1) z r|+
      |p878zr_Qcoeff (r+2) (fun i => if i.val=m then t else 0) (fun _ => 1) z r-
      p878zr_Qcoeff (r+2) (fun _ => 0) (fun _ => 1) z r|) ≤
      2*((r+2-1:ℕ):ℝ)*p878zs_count m (r+1)*((2:ℝ)^r/(r.factorial:ℝ)) := by linarith
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h (pow_nonneg hR r)
    _ = _ := by
      dsimp [p878zs_count,r]
      rw [show 2*m+s+1-(2*m+1)=s by omega]
      ring

end
end Lanzarini
