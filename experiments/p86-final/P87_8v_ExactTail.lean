import P87_8u_GroupSpatialDerivatives
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

def p878v_tailConstant (C R : ℝ) (s : ℕ) : ℝ :=
  (3*C)^s*((s+1).factorial:ℝ) *
    (∑' l : ℕ, ((l:ℝ)+2)^(s+1)*(3*C*R)^l)

theorem p878v_coordinate_exact_tail (a b : ℕ → ℝ)
    (C R : ℝ) (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : ‖z‖ ≤ R) (s n : ℕ) (hsn : s ≤ n) (hn : 1 ≤ n) :
    ‖p873_series a b z s n‖ ≤
      p878v_tailConstant C R s * (n:ℝ)^(s+1)*(3*C*R)^(n-s) := by
  let q := 3*C*R
  let A := (3*C)^s*((s+1).factorial:ℝ)
  let m := n-s
  let u := fun k : ℕ => if n ≤ k+s then p878u_shiftMajorant C R s k else 0
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos hq0]; exact hCR
  have hmajor : Summable (p878u_shiftMajorant C R s) := by
    convert (summable_choose_mul_geometric_of_norm_lt_one (s+1) hq).mul_left A using 1
    funext k
    unfold p878u_shiftMajorant
    simp [q,A,mul_assoc]
  have hu : Summable u := Summable.of_nonneg_of_le
    (fun k => by dsimp [u]; split_ifs <;> (try rfl) <;> unfold p878u_shiftMajorant <;> positivity)
    (fun k => by dsimp [u]; split_ifs <;> (try rfl) <;> unfold p878u_shiftMajorant <;> positivity) hmajor
  have hpref : (∑ k ∈ Finset.range m, u k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hh := Finset.mem_range.mp hk
    have hh' : ¬ n ≤ k+s := by dsimp [m] at hh; omega
    simp [u,hh']
  have hshift := hu.sum_add_tsum_nat_add m
  rw [hpref,zero_add] at hshift
  have hbase : Summable (fun l : ℕ => ((l:ℝ)+2)^(s+1)*q^l) := by
    have hg := summable_pow_mul_geometric_of_norm_lt_one (s+1) hq
    have ht := (summable_nat_add_iff 2).2 hg
    have h := ht.mul_left (q^2)⁻¹
    convert h using 1
    funext l
    push_cast
    rw [pow_add]
    field_simp [ne_of_gt hq0] <;> rw [pow_add q l 2]
  have hbnd (l : ℕ) : u (l+m) ≤ (A*(n:ℝ)^(s+1)*q^m)*(((l:ℝ)+2)^(s+1)*q^l) := by
    have hm : l+m+s = l+n := by dsimp [m]; omega
    have hi : n ≤ l+m+s := by omega
    have hc : ((l+m+(s+1)).choose (s+1):ℝ) ≤ ((n:ℝ)*((l:ℝ)+2))^(s+1) := by
      have hh : (l+m+(s+1)).choose (s+1) ≤ (l+m+(s+1))^(s+1) := Nat.choose_le_pow _ _
      apply (show ((l+m+(s+1)).choose (s+1):ℝ) ≤ ((l+m+(s+1):ℕ):ℝ)^(s+1) by exact_mod_cast hh).trans
      have he : l+m+(s+1) = l+n+1 := by omega
      rw [he]
      push_cast
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      gcongr
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (show 0 ≤ (l:ℝ)+1 by positivity)]
    simp only [u,if_pos hi,p878u_shiftMajorant]
    change A * ((l+m+(s+1)).choose (s+1):ℝ)*q^(l+m) ≤ _
    rw [pow_add q l m]
    calc
      _ ≤ A*((n:ℝ)*((l:ℝ)+2))^(s+1)*(q^l*q^m) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hv : Summable (fun l : ℕ => (A*(n:ℝ)^(s+1)*q^m)*(((l:ℝ)+2)^(s+1)*q^l)) := hbase.mul_left _
  calc
    ‖p873_series a b z s n‖ ≤ ∑' k, u k := p878u_spatial_coordinate_bound a b C R hC hR.le hCR ha hb z hz s n
    _ = ∑' l, u (l+m) := hshift.symm
    _ ≤ ∑' l : ℕ, (A*(n:ℝ)^(s+1)*q^m)*(((l:ℝ)+2)^(s+1)*q^l) :=
      ((summable_nat_add_iff m).2 hu).tsum_le_tsum hbnd hv
    _ = _ := by rw [tsum_mul_left]; unfold p878v_tailConstant; change (A*(n:ℝ)^(s+1)*q^m)*(∑' l : ℕ, ((l:ℝ)+2)^(s+1)*q^l) = A*(∑' l : ℕ, ((l:ℝ)+2)^(s+1)*q^l)*(n:ℝ)^(s+1)*q^m; ring

#print axioms p878v_coordinate_exact_tail
end
end Lanzarini
