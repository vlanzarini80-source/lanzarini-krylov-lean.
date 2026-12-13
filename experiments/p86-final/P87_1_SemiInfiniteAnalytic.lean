import P87_FinitePhysicalBridge
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.PSeries

open Filter Asymptotics
open scoped Topology BigOperators ENNReal
namespace Lanzarini
noncomputable section

-- The semi-infinite Jacobi action, with b(n) joining n-1 to n.
-- The missing left edge at zero is explicitly omitted.
abbrev p871_L2 := lp (fun _ : ℕ => ℂ) (2 : ℝ≥0∞)

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def p871_step (a b : ℕ → ℝ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  (a n : ℂ)*x n + (b (n+1) : ℂ)*x (n+1) +
    (if n = 0 then 0 else (b n : ℂ)*x (n-1))

theorem p871_step_support (a b : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ)
    (hx : ∀ n, k < n → x n = 0) :
    ∀ n, k+1 < n → p871_step a b x n = 0 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  simp [p871_step,hn0,hx n (by omega),hx (n+1) (by omega),
    hx (n-1) (by omega)]

def p871_power (a b : ℕ → ℝ) : ℕ → ℕ → ℂ
  | 0 => fun n => if n = 0 then 1 else 0
  | k+1 => p871_step a b (p871_power a b k)

theorem p871_power_support (a b : ℕ → ℝ) (k : ℕ) :
    ∀ n, k < n → p871_power a b k n = 0 := by
  induction k with
  | zero =>
    intro n hn
    simp [p871_power,show n ≠ 0 by omega]
  | succ k ih =>
    exact p871_step_support a b (p871_power a b k) k ih

def p871_cut (M : ℕ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n < M then x n else 0

def p871_truncated (M : ℕ) (a b : ℕ → ℝ) : ℕ → ℕ → ℂ
  | 0 => p871_cut M (p871_power a b 0)
  | k+1 => p871_cut M (p871_step a b (p871_truncated M a b k))

theorem p871_cut_eq (M k : ℕ) (x : ℕ → ℂ) (hk : k < M)
    (hx : ∀ n, k < n → x n = 0) : p871_cut M x = x := by
  funext n
  by_cases hn : n < M
  · simp [p871_cut,hn]
  · simp [p871_cut,hn,hx n (by omega)]

theorem p871_truncation_locality (M : ℕ) (a b : ℕ → ℝ)
    (k : ℕ) (hk : k < M) :
    p871_truncated M a b k = p871_power a b k := by
  induction k with
  | zero =>
    exact p871_cut_eq M 0 _ hk (p871_power_support a b 0)
  | succ k ih =>
    change p871_cut M (p871_step a b (p871_truncated M a b k)) = _
    rw [ih (by omega)]
    exact p871_cut_eq M (k+1) _ hk (p871_power_support a b (k+1))

theorem p871_finite_mem (x : ℕ → ℂ) (k : ℕ)
    (hx : ∀ n, k < n → x n = 0) : Memℓp x (2 : ℝ≥0∞) := by
  have hf : Set.Finite {n : ℕ | x n ≠ 0} := by
    refine (Finset.range (k+1)).finite_toSet.subset ?_
    intro n hn
    simp only [Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_range] at hn ⊢
    by_contra h
    exact hn (hx n (by omega))
  exact (memℓp_zero hf).of_exponent_ge (by norm_num)

-- A genuine partially defined linear operator on the Hilbert sequence space.
-- Its domain consists exactly of the finitely supported sequences.
def p871_domain : Submodule ℂ p871_L2 where
  carrier := {x | ∃ k : ℕ, ∀ n, k < n → x n = 0}
  zero_mem' := ⟨0, by intro n hn; rfl⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨k,hk⟩ := hx
    obtain ⟨l,hl⟩ := hy
    refine ⟨max k l,?_⟩
    intro n hn
    change x n + y n = 0
    rw [hk n (lt_of_le_of_lt (le_max_left _ _) hn),
      hl n (lt_of_le_of_lt (le_max_right _ _) hn),add_zero]
  smul_mem' := by
    intro c x hx
    obtain ⟨k,hk⟩ := hx
    refine ⟨k,?_⟩
    intro n hn
    change c*x n = 0
    rw [hk n hn,mul_zero]

def p871_minimal (a b : ℕ → ℝ) : p871_L2 →ₗ.[ℂ] p871_L2 where
  domain := p871_domain
  toFun := {
    toFun := fun x => ⟨p871_step a b (fun n => x.val n), by
      obtain ⟨k,hk⟩ := x.property
      exact p871_finite_mem _ (k+1)
        (p871_step_support a b (fun n => x.val n) k hk)⟩
    map_add' := by
      intro x y
      apply lp.ext
      funext n
      change p871_step a b (fun i => x.val i + y.val i) n =
        p871_step a b (fun i => x.val i) n + p871_step a b (fun i => y.val i) n
      by_cases hn : n = 0 <;> simp [p871_step,hn] <;> ring
    map_smul' := by
      intro c x
      apply lp.ext
      funext n
      change p871_step a b (fun i => c*x.val i) n =
        c*p871_step a b (fun i => x.val i) n
      by_cases hn : n = 0 <;> simp [p871_step,hn] <;> ring }

def p871_powerL2 (a b : ℕ → ℝ) (k : ℕ) : p871_L2 :=
  ⟨p871_power a b k,p871_finite_mem _ k (p871_power_support a b k)⟩

theorem p871_power_domain (a b : ℕ → ℝ) (k : ℕ) :
    p871_powerL2 a b k ∈ (p871_minimal a b).domain :=
  ⟨k,p871_power_support a b k⟩

theorem p871_power_step (a b : ℕ → ℝ) (k : ℕ) :
    (p871_minimal a b) ⟨p871_powerL2 a b k,p871_power_domain a b k⟩ =
      p871_powerL2 a b (k+1) := by
  apply lp.ext
  rfl

theorem p871_powerL2_sum (a b : ℕ → ℝ) (k : ℕ) :
    p871_powerL2 a b k =
      ∑ n ∈ Finset.range (k+1), lp.single (2 : ℝ≥0∞) n (p871_power a b k n) := by
  apply lp.ext
  funext n
  simp only [p871_powerL2,lp.coeFn_sum,lp.coeFn_single,
    Finset.sum_apply,Finset.sum_pi_single]
  split_ifs with hn
  · rfl
  · exact p871_power_support a b k n (by
      have hh := hn
      simp only [Finset.mem_range] at hh
      omega)

def p871_mass (x : ℕ → ℂ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ‖x i‖

-- Bound the finite l1 mass by column sums. The l2 norm is bounded
-- by this mass, so no extra sqrt(k+1) loss enters the factorial estimate.
theorem p871_mass_step (a b : ℕ → ℝ) (x : ℕ → ℂ) (k : ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (hx : ∀ n, k < n → x n = 0) :
    p871_mass (p871_step a b x) (k+1) ≤
      (3*C*((k:ℝ)+2))*p871_mass x k := by
  let L : ℝ := C*((k:ℝ)+2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hpoint (i : ℕ) (hi : i < k+2) :
      C*((i:ℝ)+1) ≤ L := by
    dsimp [L]
    apply mul_le_mul_of_nonneg_left _ hC
    exact_mod_cast (show i+1 ≤ k+2 by omega)
  have hfull : (∑ i ∈ Finset.range (k+2), ‖x i‖) = p871_mass x k := by
    rw [Finset.sum_range_succ]
    simp [p871_mass,hx (k+1) (by omega)]
  have hshift : (∑ i ∈ Finset.range (k+1), ‖x (i+1)‖) ≤ p871_mass x k := by
    have h := Finset.sum_range_succ' (fun i => ‖x i‖) (k+1)
    rw [hfull] at h
    linarith [norm_nonneg (x 0)]
  have hA : (∑ i ∈ Finset.range (k+2), ‖(a i:ℂ)*x i‖) ≤ L*p871_mass x k := by
    calc
      _ ≤ ∑ i ∈ Finset.range (k+2), L*‖x i‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((ha i).trans (hpoint i (Finset.mem_range.mp hi))) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum,hfull]
  have hB : (∑ i ∈ Finset.range (k+2), ‖(b (i+1):ℂ)*x (i+1)‖)
      ≤ L*p871_mass x k := by
    calc
      _ = ∑ i ∈ Finset.range (k+1), ‖(b (i+1):ℂ)*x (i+1)‖ := by
        rw [Finset.sum_range_succ]
        simp [hx (k+1+1) (by omega)]
      _ ≤ ∑ i ∈ Finset.range (k+1), L*‖x (i+1)‖ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((hb (i+1)).trans (hpoint (i+1) (by omega))) (norm_nonneg _)
      _ = L*(∑ i ∈ Finset.range (k+1), ‖x (i+1)‖) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hshift hL
  let low : ℕ → ℂ := fun i => if i=0 then 0 else (b i:ℂ)*x (i-1)
  have hLow : (∑ i ∈ Finset.range (k+2), ‖low i‖) ≤ L*p871_mass x k := by
    calc
      _ = ∑ i ∈ Finset.range (k+1), ‖(b (i+1):ℂ)*x i‖ := by
        rw [Finset.sum_range_succ' (fun i => ‖low i‖) (k+1)]
        simp [low]
      _ ≤ ∑ i ∈ Finset.range (k+1), L*‖x i‖ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((hb (i+1)).trans (hpoint (i+1) (by omega))) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; rfl
  calc
    p871_mass (p871_step a b x) (k+1) ≤
        ∑ i ∈ Finset.range (k+2),
          (‖(a i:ℂ)*x i‖ + ‖(b (i+1):ℂ)*x (i+1)‖ + ‖low i‖) := by
      unfold p871_mass
      apply Finset.sum_le_sum
      intro i hi
      change ‖((a i:ℂ)*x i + (b (i+1):ℂ)*x (i+1)) + low i‖ ≤ _
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ = (∑ i ∈ Finset.range (k+2), ‖(a i:ℂ)*x i‖) +
        (∑ i ∈ Finset.range (k+2), ‖(b (i+1):ℂ)*x (i+1)‖) +
        (∑ i ∈ Finset.range (k+2), ‖low i‖) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
    _ ≤ L*p871_mass x k + L*p871_mass x k + L*p871_mass x k :=
      add_le_add (add_le_add hA hB) hLow
    _ = _ := by dsimp [L]; ring

theorem p871_mass_factorial (a b : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (k : ℕ) : p871_mass (p871_power a b k) k ≤ (3*C)^k*((k+1).factorial:ℝ) := by
  induction k with
  | zero => simp [p871_mass,p871_power]
  | succ k ih =>
    calc
      p871_mass (p871_power a b (k+1)) (k+1) ≤
          (3*C*((k:ℝ)+2))*p871_mass (p871_power a b k) k :=
        p871_mass_step a b (p871_power a b k) k C hC ha hb (p871_power_support a b k)
      _ ≤ (3*C*((k:ℝ)+2))*((3*C)^k*((k+1).factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by
        rw [pow_succ,Nat.factorial_succ (k+1)]
        push_cast
        ring

-- Equation (21), in the actual l2 norm.
theorem p871_norm_factorial (a b : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (k : ℕ) : ‖p871_powerL2 a b k‖ ≤ (3*C)^k*((k+1).factorial:ℝ) := by
  let f : ℕ → p871_L2 := fun n => lp.single (2 : ℝ≥0∞) n (p871_power a b k n)
  have hsum : p871_powerL2 a b k = ∑ n ∈ Finset.range (k+1), f n :=
    p871_powerL2_sum a b k
  have hn : ‖∑ n ∈ Finset.range (k+1), f n‖ ≤
      ∑ n ∈ Finset.range (k+1), ‖f n‖ :=
    norm_sum_le (s := Finset.range (k+1)) f
  have hm : (∑ n ∈ Finset.range (k+1), ‖f n‖) = p871_mass (p871_power a b k) k := by
    have hp2 : 0 < (2 : ℝ≥0∞) := by norm_num
    unfold p871_mass
    apply Finset.sum_congr rfl
    intro n _
    exact lp.norm_single (E := fun _ : ℕ => ℂ) hp2 n (p871_power a b k n)
  rw [hsum]
  exact hn.trans (hm.le.trans (p871_mass_factorial a b C hC ha hb k))

-- Absolute convergence of every fixed shifted vector series on the
-- complex disc. This does not yet identify the limit with a unitary
-- group or establish convergence in a closed operator's graph norm.
theorem p871_shifted_series (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) (s : ℕ) :
    Summable (fun k : ℕ =>
      (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b (k+s))) := by
  let q : ℝ := 3*C*‖z‖
  let B : ℝ := (3*C)^s*((s+1).factorial:ℝ)
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [q]; positivity)]
    exact hz
  have hm : Summable (fun k : ℕ => B*((k+(s+1)).choose (s+1):ℝ)*q^k) := by
    convert (summable_choose_mul_geometric_of_norm_lt_one (s+1) hq).mul_left B using 1
    funext k
    ring
  apply hm.of_norm_bounded
  intro k
  rw [norm_smul,norm_div,norm_pow,norm_mul,norm_neg,Complex.norm_I,one_mul]
  have hf : ‖(k.factorial:ℂ)‖ = (k.factorial:ℝ) := by simp
  rw [hf]
  calc
    _ ≤ (‖z‖^k/(k.factorial:ℝ))*((3*C)^(k+s)*((k+s+1).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (p871_norm_factorial a b C hC.le ha hb (k+s)) (by positivity)
    _ = _ := by
      have hc : ((k+(s+1)).choose (s+1):ℝ)*(k.factorial:ℝ)*((s+1).factorial:ℝ) =
          ((k+s+1).factorial:ℝ) := by
        exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k (s+1))
      rw [pow_add (3*C) k s,← hc]
      dsimp [B,q]
      simp only [mul_pow]
      field_simp [show (k.factorial:ℝ) ≠ 0 by positivity] <;> ring

theorem p871_analytic_series (a b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ n : ℕ, |a n| ≤ C*((n:ℝ)+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1))
    (z : ℂ) (hz : 3*C*‖z‖ < 1) :
    Summable (fun k : ℕ =>
      (((-Complex.I*z)^k/(k.factorial:ℂ)) • p871_powerL2 a b k)) := by
  simpa only [Nat.add_zero] using p871_shifted_series a b C hC ha hb z hz 0

-- Carleman's numerical hypothesis follows from at-most-linear
-- growth. The separate operator-theoretic implication is not assumed.
theorem p871_carleman_divergence (b : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hp : ∀ n : ℕ, 0 < b (n+1))
    (hb : ∀ n : ℕ, |b n| ≤ C*((n:ℝ)+1)) :
    ¬ Summable (fun n : ℕ => 1/b (n+1)) := by
  intro h
  have hm : Summable (fun n : ℕ => 1/(C*((n:ℝ)+2))) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
    apply one_div_le_one_div_of_le (hp n)
    have htwo : (1 : ℝ) + 1 = 2 := by norm_num
    simpa only [abs_of_pos (hp n), Nat.cast_add, Nat.cast_one, add_assoc, htwo] using hb (n+1)
  have hs : Summable (fun n : ℕ => 1/((n+2:ℕ):ℝ)) := by
    convert hm.mul_left C using 1
    funext n
    push_cast
    field_simp [hC.ne',show (n:ℝ)+2 ≠ 0 by positivity] <;> ring
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp hs)

#print axioms p871_step_support
#print axioms p871_power_support
#print axioms p871_cut_eq
#print axioms p871_truncation_locality
#print axioms p871_finite_mem
#print axioms p871_power_domain
#print axioms p871_power_step
#print axioms p871_powerL2_sum
#print axioms p871_mass_step
#print axioms p871_mass_factorial
#print axioms p871_norm_factorial
#print axioms p871_shifted_series
#print axioms p871_analytic_series
#print axioms p871_carleman_divergence
end
end Lanzarini
