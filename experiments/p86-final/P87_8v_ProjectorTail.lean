import P87_8v_ExactTail
open Filter
open scoped ENNReal BigOperators Topology
namespace Lanzarini
noncomputable section

theorem p878v_projector_exact_tail (a b : ℕ → ℝ)
    (C R : ℝ) (hC : 0 < C) (hR : 0 < R) (hCR : 3*C*R < 1)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) (s : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z : ℂ), ‖z‖ ≤ R → ∀ N : ℕ, s ≤ N → 1 ≤ N →
      ‖p878u_tailProj N (p873_series a b z s)‖ ≤
        B * (N:ℝ)^(s+1)*(3*C*R)^(N-s) := by
  let q := 3*C*R
  let A := p878v_tailConstant C R s
  let w : ℕ → ℝ := fun l => (((l:ℝ)+1)^(s+1)*q^l)^2
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq2 : ‖q^2‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; nlinarith
  have hA : 0 ≤ A := by dsimp [A,p878v_tailConstant]; positivity
  have hw : Summable w := by
    have hg := summable_pow_mul_geometric_of_norm_lt_one (2*(s+1)) hq2
    have ht := (summable_nat_add_iff 1).2 hg
    have h := ht.mul_left (q^2)⁻¹
    convert h using 1
    funext l
    dsimp [w]
    push_cast
    rw [pow_add (q^2) l 1,pow_one]
    rw [mul_pow,← pow_mul, Nat.mul_comm (s+1) 2, ← pow_mul, Nat.mul_comm l 2,pow_mul q 2 l]
    field_simp [ne_of_gt hq0]
  have hw0 : 0 ≤ ∑' l : ℕ,w l := tsum_nonneg (fun l => by dsimp [w]; positivity)
  refine ⟨A*Real.sqrt (∑' l : ℕ,w l),by positivity,?_⟩
  intro z hz N hs hN
  let F := A*(N:ℝ)^(s+1)*q^(N-s)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hbnd (l : ℕ) : ‖p873_series a b z s (N+l)‖^2 ≤ F^2*w l := by
    have hh := p878v_coordinate_exact_tail a b C R hC hR hCR ha hb z hz s (N+l) (by omega) (by omega)
    have hindex : N+l-s = N-s+l := by omega
    rw [hindex,pow_add (3*C*R) (N-s) l] at hh
    have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    have hlin : (↑(N+l):ℝ) ≤ (N:ℝ)*((l:ℝ)+1) := by
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ (N:ℝ)-1 by linarith) (Nat.cast_nonneg (α:=ℝ) l)]
    have he : ‖p873_series a b z s (N+l)‖ ≤ F*(((l:ℝ)+1)^(s+1)*q^l) := by
      apply hh.trans
      change A * (↑(N+l):ℝ)^(s+1)*(q^(N-s)*q^l) ≤ F*_
      calc
        _ ≤ A*((N:ℝ)*((l:ℝ)+1))^(s+1)*(q^(N-s)*q^l) := by gcongr
        _ = _ := by dsimp [F]; rw [mul_pow]; ring
    simpa only [w,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) he 2
  have hv := hw.mul_left (F^2)
  have hu : Summable (fun l : ℕ => ‖p873_series a b z s (N+l)‖^2) :=
    Summable.of_nonneg_of_le (fun l => by positivity) hbnd hv
  have hh : ‖p878u_tailProj N (p873_series a b z s)‖^2 ≤ F^2*(∑' l : ℕ,w l) := by
    rw [p878u_tailProj_norm_sq,← tsum_mul_left]
    exact hu.tsum_le_tsum hbnd hv
  have he : (F*Real.sqrt (∑' l : ℕ,w l))^2 = F^2*(∑' l : ℕ,w l) := by
    rw [mul_pow,Real.sq_sqrt hw0]
  have hnon : 0 ≤ F*Real.sqrt (∑' l : ℕ,w l) := by positivity
  have hres : ‖p878u_tailProj N (p873_series a b z s)‖ ≤ F*Real.sqrt (∑' l : ℕ,w l) := by
    nlinarith [norm_nonneg (p878u_tailProj N (p873_series a b z s))]
  calc
    _ ≤ F*Real.sqrt (∑' l : ℕ,w l) := hres
    _ = _ := by change F*Real.sqrt (∑' l : ℕ,w l) = (A*Real.sqrt (∑' l : ℕ,w l))*(N:ℝ)^(s+1)*q^(N-s); dsimp [F]; ring

#print axioms p878v_projector_exact_tail
end
end Lanzarini
