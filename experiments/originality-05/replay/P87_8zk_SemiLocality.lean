import P87_8zg_SemiInfinite
import P87_8zh_Sharp
namespace Lanzarini
noncomputable section

def p878zk_flat : ℕ → ℝ := fun _ => 0
def p878zk_bump (m : ℕ) : ℕ → ℝ := fun n => if n=m then 1 else 0
def p878zk_edges : ℕ → ℝ := fun _ => 1

theorem p878zk_bump_bound (m n : ℕ) : |p878zk_bump m n| ≤ 1 := by
  by_cases h : n=m <;> simp [p878zk_bump,h]

theorem p878zk_bump_gauge (m : ℕ) (hm : 1 ≤ m) : p878zk_bump m 0 = 0 := by
  simp [p878zk_bump,show 0≠m by omega]

theorem p878zk_bump_sup (m : ℕ) :
    (∀ n, |p878zk_bump m n-p878zk_flat n| ≤ 1) ∧
    |p878zk_bump m m-p878zk_flat m| = 1 := by
  exact ⟨fun n => by simpa [p878zk_flat] using p878zk_bump_bound m n, by simp [p878zk_bump,p878zk_flat]⟩

-- Use a fixed small radius only to identify the Taylor coefficients of
-- the semi-infinite analytic germ; the eventual radius is arbitrary.
theorem p878zk_cut_centered (a : ℕ → ℝ) (h0 : a 0=0)
    (ha : ∀ n, |a n| ≤ 1) (M : ℕ) (z : Fin M) (hz : z.val=0)
    (r : ℕ) (hr : r+1 < M) :
    p878ze_KCoeff a p878zk_edges r = p878zd_Kcoeff M (fun i => a i.val) (fun _ => 1) z r ∧
    p878ze_QCoeff a p878zk_edges r = p878za_scalarTaylorCoefficient M (fun i => a i.val) (fun _ => 1) z r := by
  have hag (n : ℕ) : |a n| ≤ (1:ℝ)*((n:ℝ)+1) := by
    apply (ha n).trans
    have hn : (0:ℝ) ≤ n := by positivity
    linarith
  have hbg (n : ℕ) : |p878zk_edges n| ≤ (1:ℝ)*((n:ℝ)+1) := by simp [p878zk_edges]
  simpa [h0,p878_finB,p878zk_edges] using
    p878zg_cut_coefficients a p878zk_edges M z hz 1 (1/10) (by norm_num) (by norm_num) (by norm_num) hag hbg r hr

theorem p878zk_semi_K_local (m r : ℕ) (hm : 1 ≤ m) (hr : r ≤ 2*m) :
    p878ze_KCoeff (p878zk_bump m) p878zk_edges r =
      p878ze_KCoeff p878zk_flat p878zk_edges r := by
  let M := 2*m+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a : Fin M → ℝ := fun i => p878zk_bump m i.val
  let c : Fin M → ℝ := fun i => p878zk_flat i.val
  let b : Fin M → ℝ := fun _ => 1
  have hp (i : Fin M) (hi : i.val < m) : a i=c i := by
    simp [a,c,p878zk_bump,p878zk_flat,show i.val≠m by omega]
  rw [(p878zk_cut_centered (p878zk_bump m) (p878zk_bump_gauge m hm) (p878zk_bump_bound m) M z rfl r (by dsimp [M]; omega)).1,
      (p878zk_cut_centered p878zk_flat rfl (by intro n; simp [p878zk_flat]) M z rfl r (by dsimp [M]; omega)).1]
  change p878zd_Kcoeff M a b z r = p878zd_Kcoeff M c b z r
  by_cases h : r=2*m
  · rw [h]
    have he := p878zd_K_leading_prod a c b b m hm hp (by intros; rfl) z ⟨m,by dsimp [M]; omega⟩ rfl rfl
    apply sub_eq_zero.mp
    simpa using he
  · exact p878zd_K_below a c b b m r hp (by intros; rfl) z rfl (by omega)

theorem p878zk_semi_Q_local (m r : ℕ) (hm : 1 ≤ m) (hr : r < 2*m) :
    p878ze_QCoeff (p878zk_bump m) p878zk_edges r =
      p878ze_QCoeff p878zk_flat p878zk_edges r := by
  let M := 2*m+2
  let z : Fin M := ⟨0,by dsimp [M]; omega⟩
  let a : Fin M → ℝ := fun i => p878zk_bump m i.val
  let c : Fin M → ℝ := fun i => p878zk_flat i.val
  let b : Fin M → ℝ := fun _ => 1
  have hp (i : Fin M) (hi : i.val < m) : a i=c i := by
    simp [a,c,p878zk_bump,p878zk_flat,show i.val≠m by omega]
  rw [(p878zk_cut_centered (p878zk_bump m) (p878zk_bump_gauge m hm) (p878zk_bump_bound m) M z rfl r (by dsimp [M]; omega)).2,
      (p878zk_cut_centered p878zk_flat rfl (by intro n; simp [p878zk_flat]) M z rfl r (by dsimp [M]; omega)).2]
  exact p878za_physical_scalar_coefficient_tail M a c b m r hp z rfl hr

#print axioms p878zk_bump_bound
#print axioms p878zk_bump_gauge
#print axioms p878zk_bump_sup
#print axioms p878zk_cut_centered
#print axioms p878zk_semi_K_local
#print axioms p878zk_semi_Q_local
end
end Lanzarini
