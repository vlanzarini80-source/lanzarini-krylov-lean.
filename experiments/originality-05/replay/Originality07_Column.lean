import Originality05C_Rows
namespace Lanzarini.Originality07
open Finset Filter Originality05C
open scoped Topology
noncomputable section

theorem column_envelope (T r : ℝ) (hT : 1≤T) (hr : 0<r) :
    ∃ N : ℕ, ∃ M : ℝ, 0≤M ∧
      ∀ p ≥ N, ∀ k : ℕ, 0<k →
        rowTerm T (p+k) k*(3/2:ℝ)^k ≤ r^k+M*(9/10:ℝ)^p*(9/10:ℝ)^k := by
  have hdiv0 : 0≤72*T/r := by positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (72*T/r+16*T+2)
  have htend : Tendsto (fun n : ℕ => (n:ℝ)^2*(5/6:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num) (by norm_num)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (htend.eventually_le_const (by norm_num : (0:ℝ)<1))
  let B : ℝ := 1+∑ n ∈ range J, (n:ℝ)^2*(5/6:ℝ)^n
  have B0 : 0≤B := by
    dsimp [B]
    exact add_nonneg (by norm_num) (sum_nonneg (fun _ _ => by positivity))
  have hB (s : ℕ) : (s:ℝ)^2*(5/6:ℝ)^s≤B := by
    by_cases h : J≤s
    · exact (hJ s h).trans (le_add_of_nonneg_right (sum_nonneg (fun _ _ => by positivity)))
    · have hh := single_le_sum (f:=fun n : ℕ => (n:ℝ)^2*(5/6:ℝ)^n)
          (fun _ _ => by positivity) (mem_range.mpr (by omega : s<J))
      exact hh.trans (le_add_of_nonneg_left (by norm_num))
  refine ⟨N,48*T*B,by positivity,?_⟩
  intro p hp k hk
  let s := p+k
  have hs : (72*T/r+16*T+2)≤(s:ℝ) := hN.trans (by exact_mod_cast (show N≤s by omega))
  have hs2 : 2≤s := by exact_mod_cast (show (2:ℝ)≤s by linarith)
  have hp0 : 0<p := by
    have hh : 72*T/r+16*T+2≤(p:ℝ) := hN.trans (by exact_mod_cast hp)
    by_contra! h
    have : p=0 := by omega
    simp [this] at hh
    linarith
  have hks : k<s := by omega
  by_cases hn : 2*k≤s
  · have hh := rowTerm_near T (by linarith) s k (by omega) hks hn
    have hbase : 48*T/(s:ℝ)*(3/2)≤r := by
      have h1 : 72*T/r≤(s:ℝ) := by linarith
      have h2 := (div_le_iff₀ hr).mp h1
      have h3 : 72*T/(s:ℝ)≤r := (div_le_iff₀ (by positivity : 0<(s:ℝ))).mpr (by linarith)
      calc
        _ = 72*T/(s:ℝ) := by ring
        _ ≤ r := h3
    calc
      _ ≤ (48*T/(s:ℝ))^k*(3/2:ℝ)^k := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = (48*T/(s:ℝ)*(3/2))^k := by rw [mul_pow]
      _ ≤ r^k := pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hh := rowTerm_far T hT s k hs2 (by linarith) hks (by omega)
    have hBk := hB s
    calc
      _ ≤ (48*T*(s:ℝ)^2*(1/2:ℝ)^s)*(3/2:ℝ)^k :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ ≤ (48*T*(s:ℝ)^2*(1/2:ℝ)^s)*(3/2:ℝ)^s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hks.le) (by positivity)
      _ = 48*T*((s:ℝ)^2*(5/6:ℝ)^s)*(9/10:ℝ)^s := by
        calc
          _ = 48*T*(s:ℝ)^2*((1/2:ℝ)*(3/2))^s := by rw [mul_pow]; ring
          _ = 48*T*((s:ℝ)^2*(5/6:ℝ)^s)*(9/10:ℝ)^s := by
            rw [←mul_assoc (48*T),mul_assoc (48*T*(s:ℝ)^2),←mul_pow]
            norm_num
      _ ≤ (48*T*B)*(9/10:ℝ)^s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBk (by positivity)) (by positivity)
      _ = (48*T*B)*(9/10:ℝ)^p*(9/10:ℝ)^k := by dsimp [s]; rw [pow_add]; ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)


#print axioms column_envelope
end
end Lanzarini.Originality07
