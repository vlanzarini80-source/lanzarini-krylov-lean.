import P86_91_PrefixLocality
import P85_4opt3e_RealPhysicalDeficitJets
open Filter Asymptotics
open scoped Topology BigOperators
namespace Lanzarini
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096

-- The finite polynomial evaluator is derived from the physical state recursion.
-- All six parameters remain free.
-- Generated polynomial identities, each checked from the physical recurrence.
private theorem p91_state_0 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 0 = ![1, 0, 0, 0] := by
  rfl

private theorem p91_state_1 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 1 = ![0, p, 0, 0] := by
  rw [p85_opt3b_real_succ, p91_state_0]
  funext j
  fin_cases j <;> simp [p85_opt3b_realStep] <;> ring

private theorem p91_state_2 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 2 = ![p^2, p*d, p*q, 0] := by
  rw [p85_opt3b_real_succ, p91_state_1]
  funext j
  fin_cases j <;> simp [p85_opt3b_realStep] <;> ring

private theorem p91_state_3 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 3 = ![p^2*d, p*d^2 + p*q^2 + p^3, p*q*e + p*q*d, p*q*r] := by
  rw [p85_opt3b_real_succ, p91_state_2]
  funext j
  fin_cases j <;> simp [p85_opt3b_realStep] <;> ring

private theorem p91_state_4 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 4 = ![p^2*d^2 + p^2*q^2 + p^4, p*d^3 + p*q^2*e + 2*p*q^2*d + 2*p^3*d, p*q*e^2 + p*q*d*e + p*q*d^2 + p*q*r^2 + p*q^3 + p^3*q, p*q*r*f + p*q*r*e + p*q*r*d] := by
  rw [p85_opt3b_real_succ, p91_state_3]
  funext j
  fin_cases j <;> simp [p85_opt3b_realStep] <;> ring

private theorem p91_state_5 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 5 = ![p^2*d^3 + p^2*q^2*e + 2*p^2*q^2*d + 2*p^4*d, p*d^4 + p*q^2*e^2 + 2*p*q^2*d*e + 3*p*q^2*d^2 + p*q^2*r^2 + p*q^4 + 3*p^3*d^2 + 2*p^3*q^2 + p^5, p*q*e^3 + p*q*d*e^2 + p*q*d^2*e + p*q*d^3 + p*q*r^2*f + 2*p*q*r^2*e + p*q*r^2*d + 2*p*q^3*e + 2*p*q^3*d + p^3*q*e + 2*p^3*q*d, p*q*r*f^2 + p*q*r*e*f + p*q*r*e^2 + p*q*r*d*f + p*q*r*d*e + p*q*r*d^2 + p*q*r^3 + p*q^3*r + p^3*q*r] := by
  rw [p85_opt3b_real_succ, p91_state_4]
  funext j
  fin_cases j <;> simp [p85_opt3b_realStep] <;> ring

private theorem p91_state_6 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 6 = ![p^2*d^4 + p^2*q^2*e^2 + 2*p^2*q^2*d*e + 3*p^2*q^2*d^2 + p^2*q^2*r^2 + p^2*q^4 + 3*p^4*d^2 + 2*p^4*q^2 + p^6, p*d^5 + p*q^2*e^3 + 2*p*q^2*d*e^2 + 3*p*q^2*d^2*e + 4*p*q^2*d^3 + p*q^2*r^2*f + 2*p*q^2*r^2*e + 2*p*q^2*r^2*d + 2*p*q^4*e + 3*p*q^4*d + 4*p^3*d^3 + 2*p^3*q^2*e + 6*p^3*q^2*d + 3*p^5*d, p*q*e^4 + p*q*d*e^3 + p*q*d^2*e^2 + p*q*d^3*e + p*q*d^4 + p*q*r^2*f^2 + 2*p*q*r^2*e*f + 3*p*q*r^2*e^2 + p*q*r^2*d*f + 2*p*q*r^2*d*e + p*q*r^2*d^2 + p*q*r^4 + 3*p*q^3*e^2 + 4*p*q^3*d*e + 3*p*q^3*d^2 + 2*p*q^3*r^2 + p*q^5 + p^3*q*e^2 + 2*p^3*q*d*e + 3*p^3*q*d^2 + p^3*q*r^2 + 2*p^3*q^3 + p^5*q, p*q*r*f^3 + p*q*r*e*f^2 + p*q*r*e^2*f + p*q*r*e^3 + p*q*r*d*f^2 + p*q*r*d*e*f + p*q*r*d*e^2 + p*q*r*d^2*f + p*q*r*d^2*e + p*q*r*d^3 + 2*p*q*r^3*f + 2*p*q*r^3*e + p*q*r^3*d + p*q^3*r*f + 2*p*q^3*r*e + 2*p*q^3*r*d + p^3*q*r*f + p^3*q*r*e + 2*p^3*q*r*d] := by
  rw [p85_opt3b_real_succ, p91_state_5]
  funext j
  fin_cases j <;> simp [p85_opt3b_realStep] <;> ring

private theorem p91_state_7 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 7 = ![p^2*d^5 + p^2*q^2*e^3 + 2*p^2*q^2*d*e^2 + 3*p^2*q^2*d^2*e + 4*p^2*q^2*d^3 + p^2*q^2*r^2*f + 2*p^2*q^2*r^2*e + 2*p^2*q^2*r^2*d + 2*p^2*q^4*e + 3*p^2*q^4*d + 4*p^4*d^3 + 2*p^4*q^2*e + 6*p^4*q^2*d + 3*p^6*d, p*d^6 + p*q^2*e^4 + 2*p*q^2*d*e^3 + 3*p*q^2*d^2*e^2 + 4*p*q^2*d^3*e + 5*p*q^2*d^4 + p*q^2*r^2*f^2 + 2*p*q^2*r^2*e*f + 3*p*q^2*r^2*e^2 + 2*p*q^2*r^2*d*f + 4*p*q^2*r^2*d*e + 3*p*q^2*r^2*d^2 + p*q^2*r^4 + 3*p*q^4*e^2 + 6*p*q^4*d*e + 6*p*q^4*d^2 + 2*p*q^4*r^2 + p*q^6 + 5*p^3*d^4 + 2*p^3*q^2*e^2 + 6*p^3*q^2*d*e + 12*p^3*q^2*d^2 + 2*p^3*q^2*r^2 + 3*p^3*q^4 + 6*p^5*d^2 + 3*p^5*q^2 + p^7, p*q*e^5 + p*q*d*e^4 + p*q*d^2*e^3 + p*q*d^3*e^2 + p*q*d^4*e + p*q*d^5 + p*q*r^2*f^3 + 2*p*q*r^2*e*f^2 + 3*p*q*r^2*e^2*f + 4*p*q*r^2*e^3 + p*q*r^2*d*f^2 + 2*p*q*r^2*d*e*f + 3*p*q*r^2*d*e^2 + p*q*r^2*d^2*f + 2*p*q*r^2*d^2*e + p*q*r^2*d^3 + 2*p*q*r^4*f + 3*p*q*r^4*e + p*q*r^4*d + 4*p*q^3*e^3 + 6*p*q^3*d*e^2 + 6*p*q^3*d^2*e + 4*p*q^3*d^3 + 2*p*q^3*r^2*f + 6*p*q^3*r^2*e + 4*p*q^3*r^2*d + 3*p*q^5*e + 3*p*q^5*d + p^3*q*e^3 + 2*p^3*q*d*e^2 + 3*p^3*q*d^2*e + 4*p^3*q*d^3 + p^3*q*r^2*f + 2*p^3*q*r^2*e + 2*p^3*q*r^2*d + 4*p^3*q^3*e + 6*p^3*q^3*d + p^5*q*e + 3*p^5*q*d, p*q*r*f^4 + p*q*r*e*f^3 + p*q*r*e^2*f^2 + p*q*r*e^3*f + p*q*r*e^4 + p*q*r*d*f^3 + p*q*r*d*e*f^2 + p*q*r*d*e^2*f + p*q*r*d*e^3 + p*q*r*d^2*f^2 + p*q*r*d^2*e*f + p*q*r*d^2*e^2 + p*q*r*d^3*f + p*q*r*d^3*e + p*q*r*d^4 + 3*p*q*r^3*f^2 + 4*p*q*r^3*e*f + 3*p*q*r^3*e^2 + 2*p*q*r^3*d*f + 2*p*q*r^3*d*e + p*q*r^3*d^2 + p*q*r^5 + p*q^3*r*f^2 + 2*p*q^3*r*e*f + 3*p*q^3*r*e^2 + 2*p*q^3*r*d*f + 4*p*q^3*r*d*e + 3*p*q^3*r*d^2 + 2*p*q^3*r^3 + p*q^5*r + p^3*q*r*f^2 + p^3*q*r*e*f + p^3*q*r*e^2 + 2*p^3*q*r*d*f + 2*p^3*q*r*d*e + 3*p^3*q*r*d^2 + p^3*q*r^3 + 2*p^3*q^3*r + p^5*q*r] := by
  rw [p85_opt3b_real_succ, p91_state_6]
  funext j
  fin_cases j <;> simp [p85_opt3b_realStep] <;> ring

private theorem p91_component_0_1 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 0 (1 : Fin 4) = 0 := by
  rw [p91_state_0]
  rfl

private theorem p91_component_0_2 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 0 (2 : Fin 4) = 0 := by
  rw [p91_state_0]
  rfl

private theorem p91_component_0_3 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 0 (3 : Fin 4) = 0 := by
  rw [p91_state_0]
  rfl

private theorem p91_component_1_1 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 1 (1 : Fin 4) = p := by
  rw [p91_state_1]
  rfl

private theorem p91_component_1_2 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 1 (2 : Fin 4) = 0 := by
  rw [p91_state_1]
  rfl

private theorem p91_component_1_3 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 1 (3 : Fin 4) = 0 := by
  rw [p91_state_1]
  rfl

private theorem p91_component_2_1 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 2 (1 : Fin 4) = p*d := by
  rw [p91_state_2]
  rfl

private theorem p91_component_2_2 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 2 (2 : Fin 4) = p*q := by
  rw [p91_state_2]
  rfl

private theorem p91_component_2_3 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 2 (3 : Fin 4) = 0 := by
  rw [p91_state_2]
  rfl

private theorem p91_component_3_1 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 3 (1 : Fin 4) = p*d^2 + p*q^2 + p^3 := by
  rw [p91_state_3]
  rfl

private theorem p91_component_3_2 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 3 (2 : Fin 4) = p*q*e + p*q*d := by
  rw [p91_state_3]
  rfl

private theorem p91_component_3_3 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 3 (3 : Fin 4) = p*q*r := by
  rw [p91_state_3]
  rfl

private theorem p91_component_4_1 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 4 (1 : Fin 4) = p*d^3 + p*q^2*e + 2*p*q^2*d + 2*p^3*d := by
  rw [p91_state_4]
  rfl

private theorem p91_component_4_2 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 4 (2 : Fin 4) = p*q*e^2 + p*q*d*e + p*q*d^2 + p*q*r^2 + p*q^3 + p^3*q := by
  rw [p91_state_4]
  rfl

private theorem p91_component_4_3 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 4 (3 : Fin 4) = p*q*r*f + p*q*r*e + p*q*r*d := by
  rw [p91_state_4]
  rfl

private theorem p91_component_5_1 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 5 (1 : Fin 4) = p*d^4 + p*q^2*e^2 + 2*p*q^2*d*e + 3*p*q^2*d^2 + p*q^2*r^2 + p*q^4 + 3*p^3*d^2 + 2*p^3*q^2 + p^5 := by
  rw [p91_state_5]
  rfl

private theorem p91_component_5_2 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 5 (2 : Fin 4) = p*q*e^3 + p*q*d*e^2 + p*q*d^2*e + p*q*d^3 + p*q*r^2*f + 2*p*q*r^2*e + p*q*r^2*d + 2*p*q^3*e + 2*p*q^3*d + p^3*q*e + 2*p^3*q*d := by
  rw [p91_state_5]
  rfl

private theorem p91_component_5_3 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 5 (3 : Fin 4) = p*q*r*f^2 + p*q*r*e*f + p*q*r*e^2 + p*q*r*d*f + p*q*r*d*e + p*q*r*d^2 + p*q*r^3 + p*q^3*r + p^3*q*r := by
  rw [p91_state_5]
  rfl

private theorem p91_component_6_1 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 6 (1 : Fin 4) = p*d^5 + p*q^2*e^3 + 2*p*q^2*d*e^2 + 3*p*q^2*d^2*e + 4*p*q^2*d^3 + p*q^2*r^2*f + 2*p*q^2*r^2*e + 2*p*q^2*r^2*d + 2*p*q^4*e + 3*p*q^4*d + 4*p^3*d^3 + 2*p^3*q^2*e + 6*p^3*q^2*d + 3*p^5*d := by
  rw [p91_state_6]
  rfl

private theorem p91_component_6_2 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 6 (2 : Fin 4) = p*q*e^4 + p*q*d*e^3 + p*q*d^2*e^2 + p*q*d^3*e + p*q*d^4 + p*q*r^2*f^2 + 2*p*q*r^2*e*f + 3*p*q*r^2*e^2 + p*q*r^2*d*f + 2*p*q*r^2*d*e + p*q*r^2*d^2 + p*q*r^4 + 3*p*q^3*e^2 + 4*p*q^3*d*e + 3*p*q^3*d^2 + 2*p*q^3*r^2 + p*q^5 + p^3*q*e^2 + 2*p^3*q*d*e + 3*p^3*q*d^2 + p^3*q*r^2 + 2*p^3*q^3 + p^5*q := by
  rw [p91_state_6]
  rfl

private theorem p91_component_6_3 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 6 (3 : Fin 4) = p*q*r*f^3 + p*q*r*e*f^2 + p*q*r*e^2*f + p*q*r*e^3 + p*q*r*d*f^2 + p*q*r*d*e*f + p*q*r*d*e^2 + p*q*r*d^2*f + p*q*r*d^2*e + p*q*r*d^3 + 2*p*q*r^3*f + 2*p*q*r^3*e + p*q*r^3*d + p*q^3*r*f + 2*p*q^3*r*e + 2*p*q^3*r*d + p^3*q*r*f + p^3*q*r*e + 2*p^3*q*r*d := by
  rw [p91_state_6]
  rfl

private theorem p91_component_7_1 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 7 (1 : Fin 4) = p*d^6 + p*q^2*e^4 + 2*p*q^2*d*e^3 + 3*p*q^2*d^2*e^2 + 4*p*q^2*d^3*e + 5*p*q^2*d^4 + p*q^2*r^2*f^2 + 2*p*q^2*r^2*e*f + 3*p*q^2*r^2*e^2 + 2*p*q^2*r^2*d*f + 4*p*q^2*r^2*d*e + 3*p*q^2*r^2*d^2 + p*q^2*r^4 + 3*p*q^4*e^2 + 6*p*q^4*d*e + 6*p*q^4*d^2 + 2*p*q^4*r^2 + p*q^6 + 5*p^3*d^4 + 2*p^3*q^2*e^2 + 6*p^3*q^2*d*e + 12*p^3*q^2*d^2 + 2*p^3*q^2*r^2 + 3*p^3*q^4 + 6*p^5*d^2 + 3*p^5*q^2 + p^7 := by
  rw [p91_state_7]
  rfl

private theorem p91_component_7_2 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 7 (2 : Fin 4) = p*q*e^5 + p*q*d*e^4 + p*q*d^2*e^3 + p*q*d^3*e^2 + p*q*d^4*e + p*q*d^5 + p*q*r^2*f^3 + 2*p*q*r^2*e*f^2 + 3*p*q*r^2*e^2*f + 4*p*q*r^2*e^3 + p*q*r^2*d*f^2 + 2*p*q*r^2*d*e*f + 3*p*q*r^2*d*e^2 + p*q*r^2*d^2*f + 2*p*q*r^2*d^2*e + p*q*r^2*d^3 + 2*p*q*r^4*f + 3*p*q*r^4*e + p*q*r^4*d + 4*p*q^3*e^3 + 6*p*q^3*d*e^2 + 6*p*q^3*d^2*e + 4*p*q^3*d^3 + 2*p*q^3*r^2*f + 6*p*q^3*r^2*e + 4*p*q^3*r^2*d + 3*p*q^5*e + 3*p*q^5*d + p^3*q*e^3 + 2*p^3*q*d*e^2 + 3*p^3*q*d^2*e + 4*p^3*q*d^3 + p^3*q*r^2*f + 2*p^3*q*r^2*e + 2*p^3*q*r^2*d + 4*p^3*q^3*e + 6*p^3*q^3*d + p^5*q*e + 3*p^5*q*d := by
  rw [p91_state_7]
  rfl

private theorem p91_component_7_3 (p q r d e f : ℝ) :
    p85_opt3b_realState p q r d e f 7 (3 : Fin 4) = p*q*r*f^4 + p*q*r*e*f^3 + p*q*r*e^2*f^2 + p*q*r*e^3*f + p*q*r*e^4 + p*q*r*d*f^3 + p*q*r*d*e*f^2 + p*q*r*d*e^2*f + p*q*r*d*e^3 + p*q*r*d^2*f^2 + p*q*r*d^2*e*f + p*q*r*d^2*e^2 + p*q*r*d^3*f + p*q*r*d^3*e + p*q*r*d^4 + 3*p*q*r^3*f^2 + 4*p*q*r^3*e*f + 3*p*q*r^3*e^2 + 2*p*q*r^3*d*f + 2*p*q*r^3*d*e + p*q*r^3*d^2 + p*q*r^5 + p*q^3*r*f^2 + 2*p*q^3*r*e*f + 3*p*q^3*r*e^2 + 2*p*q^3*r*d*f + 4*p*q^3*r*d*e + 3*p*q^3*r*d^2 + 2*p*q^3*r^3 + p*q^5*r + p^3*q*r*f^2 + p^3*q*r*e*f + p^3*q*r*e^2 + 2*p^3*q*r*d*f + 2*p^3*q*r*d*e + 3*p^3*q*r*d^2 + p^3*q*r^3 + 2*p^3*q^3*r + p^5*q*r := by
  rw [p91_state_7]
  rfl

private theorem p91_choose_0_0 : Nat.choose 0 0 = 1 := by decide
private theorem p91_choose_1_0 : Nat.choose 1 0 = 1 := by decide
private theorem p91_choose_1_1 : Nat.choose 1 1 = 1 := by decide
private theorem p91_choose_2_0 : Nat.choose 2 0 = 1 := by decide
private theorem p91_choose_2_1 : Nat.choose 2 1 = 2 := by decide
private theorem p91_choose_2_2 : Nat.choose 2 2 = 1 := by decide
private theorem p91_choose_3_0 : Nat.choose 3 0 = 1 := by decide
private theorem p91_choose_3_1 : Nat.choose 3 1 = 3 := by decide
private theorem p91_choose_3_2 : Nat.choose 3 2 = 3 := by decide
private theorem p91_choose_3_3 : Nat.choose 3 3 = 1 := by decide
private theorem p91_choose_4_0 : Nat.choose 4 0 = 1 := by decide
private theorem p91_choose_4_1 : Nat.choose 4 1 = 4 := by decide
private theorem p91_choose_4_2 : Nat.choose 4 2 = 6 := by decide
private theorem p91_choose_4_3 : Nat.choose 4 3 = 4 := by decide
private theorem p91_choose_4_4 : Nat.choose 4 4 = 1 := by decide
private theorem p91_choose_5_0 : Nat.choose 5 0 = 1 := by decide
private theorem p91_choose_5_1 : Nat.choose 5 1 = 5 := by decide
private theorem p91_choose_5_2 : Nat.choose 5 2 = 10 := by decide
private theorem p91_choose_5_3 : Nat.choose 5 3 = 10 := by decide
private theorem p91_choose_5_4 : Nat.choose 5 4 = 5 := by decide
private theorem p91_choose_5_5 : Nat.choose 5 5 = 1 := by decide
private theorem p91_choose_6_0 : Nat.choose 6 0 = 1 := by decide
private theorem p91_choose_6_1 : Nat.choose 6 1 = 6 := by decide
private theorem p91_choose_6_2 : Nat.choose 6 2 = 15 := by decide
private theorem p91_choose_6_3 : Nat.choose 6 3 = 20 := by decide
private theorem p91_choose_6_4 : Nat.choose 6 4 = 15 := by decide
private theorem p91_choose_6_5 : Nat.choose 6 5 = 6 := by decide
private theorem p91_choose_6_6 : Nat.choose 6 6 = 1 := by decide
private theorem p91_choose_7_0 : Nat.choose 7 0 = 1 := by decide
private theorem p91_choose_7_1 : Nat.choose 7 1 = 7 := by decide
private theorem p91_choose_7_2 : Nat.choose 7 2 = 21 := by decide
private theorem p91_choose_7_3 : Nat.choose 7 3 = 35 := by decide
private theorem p91_choose_7_4 : Nat.choose 7 4 = 35 := by decide
private theorem p91_choose_7_5 : Nat.choose 7 5 = 21 := by decide
private theorem p91_choose_7_6 : Nat.choose 7 6 = 7 := by decide
private theorem p91_choose_7_7 : Nat.choose 7 7 = 1 := by decide

private theorem p91_prob_0_1 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 1 0 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_1,
    p91_choose_0_0,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_0_2 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 2 0 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_2,
    p91_choose_0_0,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_0_3 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 3 0 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_3,
    p91_choose_0_0,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_1_1 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 1 1 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_1, p91_component_1_1,
    p91_choose_1_0, p91_choose_1_1,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_1_2 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 2 1 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_2, p91_component_1_2,
    p91_choose_1_0, p91_choose_1_1,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_1_3 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 3 1 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_3, p91_component_1_3,
    p91_choose_1_0, p91_choose_1_1,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_2_1 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 1 2 = 2*p^2 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_1, p91_component_1_1, p91_component_2_1,
    p91_choose_2_0, p91_choose_2_1, p91_choose_2_2,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_2_2 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 2 2 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_2, p91_component_1_2, p91_component_2_2,
    p91_choose_2_0, p91_choose_2_1, p91_choose_2_2,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_2_3 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 3 2 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_3, p91_component_1_3, p91_component_2_3,
    p91_choose_2_0, p91_choose_2_1, p91_choose_2_2,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_3_1 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 1 3 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_1, p91_component_1_1, p91_component_2_1, p91_component_3_1,
    p91_choose_3_0, p91_choose_3_1, p91_choose_3_2, p91_choose_3_3,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_3_2 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 2 3 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_2, p91_component_1_2, p91_component_2_2, p91_component_3_2,
    p91_choose_3_0, p91_choose_3_1, p91_choose_3_2, p91_choose_3_3,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_3_3 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 3 3 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_3, p91_component_1_3, p91_component_2_3, p91_component_3_3,
    p91_choose_3_0, p91_choose_3_1, p91_choose_3_2, p91_choose_3_3,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_4_1 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 1 4 = -2*p^2*d^2 - 8*p^2*q^2 - 8*p^4 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_1, p91_component_1_1, p91_component_2_1, p91_component_3_1, p91_component_4_1,
    p91_choose_4_0, p91_choose_4_1, p91_choose_4_2, p91_choose_4_3, p91_choose_4_4,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_4_2 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 2 4 = 6*p^2*q^2 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_2, p91_component_1_2, p91_component_2_2, p91_component_3_2, p91_component_4_2,
    p91_choose_4_0, p91_choose_4_1, p91_choose_4_2, p91_choose_4_3, p91_choose_4_4,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_4_3 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 3 4 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_3, p91_component_1_3, p91_component_2_3, p91_component_3_3, p91_component_4_3,
    p91_choose_4_0, p91_choose_4_1, p91_choose_4_2, p91_choose_4_3, p91_choose_4_4,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_5_1 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 1 5 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_1, p91_component_1_1, p91_component_2_1, p91_component_3_1, p91_component_4_1, p91_component_5_1,
    p91_choose_5_0, p91_choose_5_1, p91_choose_5_2, p91_choose_5_3, p91_choose_5_4, p91_choose_5_5,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_5_2 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 2 5 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_2, p91_component_1_2, p91_component_2_2, p91_component_3_2, p91_component_4_2, p91_component_5_2,
    p91_choose_5_0, p91_choose_5_1, p91_choose_5_2, p91_choose_5_3, p91_choose_5_4, p91_choose_5_5,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_5_3 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 3 5 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_3, p91_component_1_3, p91_component_2_3, p91_component_3_3, p91_component_4_3, p91_component_5_3,
    p91_choose_5_0, p91_choose_5_1, p91_choose_5_2, p91_choose_5_3, p91_choose_5_4, p91_choose_5_5,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_6_1 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 1 6 = 2*p^2*d^4 + 12*p^2*q^2*e^2 - 6*p^2*q^2*d*e + 16*p^2*q^2*d^2 + 12*p^2*q^2*r^2 + 32*p^2*q^4 + 16*p^4*d^2 + 64*p^4*q^2 + 32*p^6 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_1, p91_component_1_1, p91_component_2_1, p91_component_3_1, p91_component_4_1, p91_component_5_1, p91_component_6_1,
    p91_choose_6_0, p91_choose_6_1, p91_choose_6_2, p91_choose_6_3, p91_choose_6_4, p91_choose_6_5, p91_choose_6_6,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_6_2 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 2 6 = -10*p^2*q^2*e^2 + 10*p^2*q^2*d*e - 10*p^2*q^2*d^2 - 30*p^2*q^2*r^2 - 30*p^2*q^4 - 30*p^4*q^2 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_2, p91_component_1_2, p91_component_2_2, p91_component_3_2, p91_component_4_2, p91_component_5_2, p91_component_6_2,
    p91_choose_6_0, p91_choose_6_1, p91_choose_6_2, p91_choose_6_3, p91_choose_6_4, p91_choose_6_5, p91_choose_6_6,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_6_3 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 3 6 = 20*p^2*q^2*r^2 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_3, p91_component_1_3, p91_component_2_3, p91_component_3_3, p91_component_4_3, p91_component_5_3, p91_component_6_3,
    p91_choose_6_0, p91_choose_6_1, p91_choose_6_2, p91_choose_6_3, p91_choose_6_4, p91_choose_6_5, p91_choose_6_6,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_7_1 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 1 7 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_1, p91_component_1_1, p91_component_2_1, p91_component_3_1, p91_component_4_1, p91_component_5_1, p91_component_6_1, p91_component_7_1,
    p91_choose_7_0, p91_choose_7_1, p91_choose_7_2, p91_choose_7_3, p91_choose_7_4, p91_choose_7_5, p91_choose_7_6, p91_choose_7_7,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_7_2 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 2 7 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_2, p91_component_1_2, p91_component_2_2, p91_component_3_2, p91_component_4_2, p91_component_5_2, p91_component_6_2, p91_component_7_2,
    p91_choose_7_0, p91_choose_7_1, p91_choose_7_2, p91_choose_7_3, p91_choose_7_4, p91_choose_7_5, p91_choose_7_6, p91_choose_7_7,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_prob_7_3 (p q r d e f : ℝ) :
    p85_opt3c_probability p q r d e f 3 7 = 0 := by
  simp only [p85_opt3c_probability, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.reduceSub]
  norm_num [p91_component_0_3, p91_component_1_3, p91_component_2_3, p91_component_3_3, p91_component_4_3, p91_component_5_3, p91_component_6_3, p91_component_7_3,
    p91_choose_7_0, p91_choose_7_1, p91_choose_7_2, p91_choose_7_3, p91_choose_7_4, p91_choose_7_5, p91_choose_7_6, p91_choose_7_7,
    p85_opt3c_phase, pow_succ, Complex.I_mul_I, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im] <;> ring

private theorem p91_K_0 (p q r d e f : ℝ) :
    p85_opt3d_K p q r d e f 0 = 0 := by
  rw [p85_opt3d_K_explicit, p91_prob_0_1, p91_prob_0_2, p91_prob_0_3]
  ring

private theorem p91_M2_0 (p q r d e f : ℝ) :
    p85_opt3d_M2 p q r d e f 0 = 0 := by
  rw [p85_opt3d_M2_explicit, p91_prob_0_1, p91_prob_0_2, p91_prob_0_3]
  ring

private theorem p91_K_1 (p q r d e f : ℝ) :
    p85_opt3d_K p q r d e f 1 = 0 := by
  rw [p85_opt3d_K_explicit, p91_prob_1_1, p91_prob_1_2, p91_prob_1_3]
  ring

private theorem p91_M2_1 (p q r d e f : ℝ) :
    p85_opt3d_M2 p q r d e f 1 = 0 := by
  rw [p85_opt3d_M2_explicit, p91_prob_1_1, p91_prob_1_2, p91_prob_1_3]
  ring

private theorem p91_K_2 (p q r d e f : ℝ) :
    p85_opt3d_K p q r d e f 2 = 2*p^2 := by
  rw [p85_opt3d_K_explicit, p91_prob_2_1, p91_prob_2_2, p91_prob_2_3]
  ring

private theorem p91_M2_2 (p q r d e f : ℝ) :
    p85_opt3d_M2 p q r d e f 2 = 2*p^2 := by
  rw [p85_opt3d_M2_explicit, p91_prob_2_1, p91_prob_2_2, p91_prob_2_3]
  ring

private theorem p91_K_3 (p q r d e f : ℝ) :
    p85_opt3d_K p q r d e f 3 = 0 := by
  rw [p85_opt3d_K_explicit, p91_prob_3_1, p91_prob_3_2, p91_prob_3_3]
  ring

private theorem p91_M2_3 (p q r d e f : ℝ) :
    p85_opt3d_M2 p q r d e f 3 = 0 := by
  rw [p85_opt3d_M2_explicit, p91_prob_3_1, p91_prob_3_2, p91_prob_3_3]
  ring

private theorem p91_K_4 (p q r d e f : ℝ) :
    p85_opt3d_K p q r d e f 4 = -2*p^2*d^2 + 4*p^2*q^2 - 8*p^4 := by
  rw [p85_opt3d_K_explicit, p91_prob_4_1, p91_prob_4_2, p91_prob_4_3]
  ring

private theorem p91_M2_4 (p q r d e f : ℝ) :
    p85_opt3d_M2 p q r d e f 4 = -2*p^2*d^2 + 16*p^2*q^2 - 8*p^4 := by
  rw [p85_opt3d_M2_explicit, p91_prob_4_1, p91_prob_4_2, p91_prob_4_3]
  ring

private theorem p91_K_5 (p q r d e f : ℝ) :
    p85_opt3d_K p q r d e f 5 = 0 := by
  rw [p85_opt3d_K_explicit, p91_prob_5_1, p91_prob_5_2, p91_prob_5_3]
  ring

private theorem p91_M2_5 (p q r d e f : ℝ) :
    p85_opt3d_M2 p q r d e f 5 = 0 := by
  rw [p85_opt3d_M2_explicit, p91_prob_5_1, p91_prob_5_2, p91_prob_5_3]
  ring

private theorem p91_K_6 (p q r d e f : ℝ) :
    p85_opt3d_K p q r d e f 6 = 2*p^2*d^4 - 8*p^2*q^2*e^2 + 14*p^2*q^2*d*e - 4*p^2*q^2*d^2 + 12*p^2*q^2*r^2 - 28*p^2*q^4 + 16*p^4*d^2 + 4*p^4*q^2 + 32*p^6 := by
  rw [p85_opt3d_K_explicit, p91_prob_6_1, p91_prob_6_2, p91_prob_6_3]
  ring

private theorem p91_M2_6 (p q r d e f : ℝ) :
    p85_opt3d_M2 p q r d e f 6 = 2*p^2*d^4 - 28*p^2*q^2*e^2 + 34*p^2*q^2*d*e - 24*p^2*q^2*d^2 + 72*p^2*q^2*r^2 - 88*p^2*q^4 + 16*p^4*d^2 - 56*p^4*q^2 + 32*p^6 := by
  rw [p85_opt3d_M2_explicit, p91_prob_6_1, p91_prob_6_2, p91_prob_6_3]
  ring

private theorem p91_K_7 (p q r d e f : ℝ) :
    p85_opt3d_K p q r d e f 7 = 0 := by
  rw [p85_opt3d_K_explicit, p91_prob_7_1, p91_prob_7_2, p91_prob_7_3]
  ring

private theorem p91_M2_7 (p q r d e f : ℝ) :
    p85_opt3d_M2 p q r d e f 7 = 0 := by
  rw [p85_opt3d_M2_explicit, p91_prob_7_1, p91_prob_7_2, p91_prob_7_3]
  ring

macro "p91_eval" : tactic =>
  `(tactic|
    (simp only [p85_opt3e_F,p85_opt3e_V,p85_opt3e_J,p85_opt3e_pair,Nat.reduceAdd]
    <;> simp only [p91_K_0, p91_M2_0,
      p91_K_1, p91_M2_1,
      p91_K_2, p91_M2_2,
      p91_K_3, p91_M2_3,
      p91_K_4, p91_M2_4,
      p91_K_5, p91_M2_5,
      p91_K_6, p91_M2_6,
      p91_K_7, p91_M2_7]
    <;> ring))

theorem p91_initial_four (p q r d e f : ℝ) (k : ℕ) (hk : k ≤ 4) :
    p85_opt3e_F p q r d e f k =
      if k = 4 then 24*p^4*d^2 else 0 := by
  interval_cases k <;> p91_eval <;> norm_num <;> ring

theorem p91_initial_six (p q r e f : ℝ) (k : ℕ) (hk : k ≤ 6) :
    p85_opt3e_F p q r 0 e f k =
      if k = 6 then 80*p^4*q^2*e^2 else 0 := by
  interval_cases k <;> p91_eval <;> norm_num <;> ring

theorem p91_real_pair_transfer (X Y X' Y' : ℕ → ℝ → ℝ) (k i j : ℕ)
    (hx : ∀ l ≤ k+i, X l 0 = X' l 0)
    (hy : ∀ l ≤ k+j, Y l 0 = Y' l 0) :
    p85_3_realPairJet X Y k i j 0 = p85_3_realPairJet X' Y' k i j 0 := by
  induction k generalizing i j with
  | zero => simp [p85_3_realPairJet,hx i (by omega),hy j (by omega)]
  | succ k ih =>
    simp only [p85_3_realPairJet]
    rw [ih (i+1) j (by intro l hl; exact hx l (by omega))
      (by intro l hl; exact hy l (by omega)),
      ih i (j+1) (by intro l hl; exact hx l (by omega))
      (by intro l hl; exact hy l (by omega))]

theorem p91_residual_transfer (N : ℕ) (a b : Fin N → ℝ)
    (z : Fin N) (hz : z.val = 0) (hN : 4 ≤ N) (ha0 : a z = 0)
    (k : ℕ) (hk : k ≤ 6) :
    p86_final_Rjet N a b z k 0 =
      p85_opt3e_F (b z) (b ⟨1,by omega⟩) (b ⟨2,by omega⟩)
        (a ⟨1,by omega⟩) (a ⟨2,by omega⟩) (a ⟨3,by omega⟩) k / 4 := by
  let p := b z
  let q := b ⟨1,by omega⟩
  let r := b ⟨2,by omega⟩
  let d := a ⟨1,by omega⟩
  let e := a ⟨2,by omega⟩
  let f := a ⟨3,by omega⟩
  let c := p84_a d e f
  let g := p84_b p q r
  have hz0 : (⟨0,by omega⟩ : Fin N) = z := Fin.ext hz.symm
  have hc : ∀ i : Fin 4, a ⟨i.val,by omega⟩ = c i := by
    intro i
    fin_cases i <;> simp [c,p84_a,d,e,f,hz0,ha0]
  have hg : ∀ i : Fin 4, i.val+1 < 4 → b ⟨i.val,by omega⟩ = g i := by
    intro i hi
    fin_cases i <;> simp [g,p84_b,p,q,r,hz0] at hi ⊢
  have hinit : p86_G_e0 (0 : Fin 4) = p81_e0 := by
    funext i
    fin_cases i <;> simp [p86_G_e0,p81_e0]
  have hK (l : ℕ) (hl : l < 8) :
      p86_1_K N a b (p86_G_e0 z) l 0 = p85_3_KJet p q r d e f l 0 := by
    unfold p86_1_K p85_3_KJet
    have hh := p86_91_prefix_moment hN a b c g hc hg z (0 : Fin 4) hz rfl
      (fun i => (i.val : ℝ)) (fun i => (i.val : ℝ)) (by intro i; rfl) l (by omega)
    rw [hinit] at hh
    exact hh
  have hM (l : ℕ) (hl : l < 8) :
      p86_1_M N a b (p86_G_e0 z) l 0 = p85_3_M2Jet p q r d e f l 0 := by
    unfold p86_1_M p85_3_M2Jet
    have hh := p86_91_prefix_moment hN a b c g hc hg z (0 : Fin 4) hz rfl
      (fun i => (i.val : ℝ)^2) (fun i => (i.val : ℝ)^2) (by intro i; rfl) l (by omega)
    rw [hinit] at hh
    exact hh
  have hV : p86_1_V N a b (p86_G_e0 z) k 0 = p85_3_VJet p q r d e f k 0 := by
    unfold p86_1_V p85_3_VJet
    rw [hM k (by omega)]
    rw [p91_real_pair_transfer _ _ (p85_3_KJet p q r d e f)
      (p85_3_KJet p q r d e f) k 0 0
      (by intro l hl; exact hK l (by omega))
      (by intro l hl; exact hK l (by omega))]
  have hJ := p91_real_pair_transfer
    (fun l => p86_1_K N a b (p86_G_e0 z) (l+1))
    (fun l => p86_1_K N a b (p86_G_e0 z) (l+1))
    (p85_3_JJet p q r d e f) (p85_3_JJet p q r d e f) k 0 0
    (by intro l hl; exact hK (l+1) (by omega))
    (by intro l hl; exact hK (l+1) (by omega))
  change p86_final_Rjet N a b z k 0 = p85_opt3e_F p q r d e f k / 4
  rw [← p85_opt3e_F_bridge]
  unfold p86_final_Rjet p85_3_FJet
  rw [hV,hJ]
  change p^2 * _ - _ / 4 = _
  ring

-- A smooth even residual with its first nonzero jet at order 2*m
-- has a remainder two orders higher.
theorem p91_even_expansion (X : ℕ → ℝ → ℝ)
    (hx : ∀ k t, HasDerivAt (X k) (X (k+1) t) t)
    (he : ∀ t, X 0 (-t) = X 0 t) (m : ℕ)
    (hz : ∀ k < 2*m, X k 0 = 0) :
    (fun t : ℝ => X 0 t - X (2*m) 0 / ((2*m).factorial : ℝ)*t^(2*m))
      =O[𝓝 0] (fun t : ℝ => t^(2*m+2)) := by
  let A := X (2*m) 0 / ((2*m).factorial : ℝ)
  let Y : ℕ → ℝ → ℝ := fun k t => X k t - iteratedDeriv k (fun s : ℝ => A*s^(2*m)) t
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => A*s^(2*m)) := by fun_prop
  have hy (k : ℕ) (t : ℝ) : HasDerivAt (Y k) (Y (k+1) t) t := by
    have hd : Differentiable ℝ (iteratedDeriv k (fun s : ℝ => A*s^(2*m))) := by
      exact ((contDiff_iff_iteratedDeriv (n := (⊤ : ℕ∞))).mp hs).2 k (by simp)
    have hh := (hd t).hasDerivAt
    rw [← iteratedDeriv_succ] at hh
    exact (hx k t).sub hh
  have hY : ∀ t, Y 0 (-t) = Y 0 t := by
    intro t
    simp only [Y,iteratedDeriv_zero,he,pow_mul,neg_sq]
  have hT := p86_final_real_taylor X hx (2*m) hz
  have hYbig : Y 0 =O[𝓝 0] (fun t : ℝ => t^(2*m+1)) := by
    simpa only [Y,iteratedDeriv_zero,A] using hT
  simpa only [Y,iteratedDeriv_zero,A] using p86_final_even_upgrade Y hy hY m hYbig

theorem p91_eq6 (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val = 0) (hN : 4 ≤ N) (hb : b z ≠ 0) :
    (fun t : ℝ => p86_91_D N a b z t -
      (a ⟨1,by omega⟩-a z)^2/4*t^2) =O[𝓝[≠] 0] (fun t : ℝ => t^4) := by
  let c : Fin N → ℝ := fun j => a j-a z
  let X := p86_final_Rjet N c b z
  have hc : c z = 0 := by simp [c]
  have hj (k : ℕ) (hk : k ≤ 4) : X k 0 =
      if k = 4 then 6*(b z)^4*(c ⟨1,by omega⟩)^2 else 0 := by
    unfold X
    rw [p91_residual_transfer N c b z hz hN hc k (by omega),p91_initial_four _ _ _ _ _ _ k hk]
    split <;> ring
  have hh := p91_even_expansion X (p86_final_Rjet_step N c b z)
    (by intro t; simp only [X,p86_final_Rjet_zero,p86_R_residual_even]) 2
    (by intro k hk; rw [hj k (by omega)]; simp [show k ≠ 4 by omega])
  have hr : (fun t : ℝ => p86_R_residual N c b z t -
      ((b z)^4*(c ⟨1,by omega⟩)^2/4)*t^4) =O[𝓝 0] (fun t : ℝ => t^6) := by
    have he : X 4 0 / (24:ℝ) = (b z)^4*(c ⟨1,by omega⟩)^2/4 := by
      rw [hj 4 (by omega)]
      norm_num
      <;> ring
    norm_num at hh
    rw [he] at hh
    simpa only [X,p86_final_Rjet_zero] using hh
  have hn := p86_M_normalize (p86_R_residual N c b z)
    (fun t => krylovVarianceAt N c b t (p86_G_e0 z)) (b z)
    ((b z)^4*(c ⟨1,by omega⟩)^2/4) 2 hb hr
    (p86_J_variance_expansion N c b z hz (by omega))
  have hs : (fun j => c j + a z) = a := by funext j; simp [c]
  have hR (t : ℝ) := p86_gauge_residual N c b (a z) t z
  have hV (t : ℝ) := p86_gauge_variance N c b (a z) t (p86_G_e0 z)
  simp only [hs] at hR hV
  have he : ((b z)^4*(c ⟨1,by omega⟩)^2/4)/(b z)^4 =
      (a ⟨1,by omega⟩-a z)^2/4 := by
    unfold c
    field_simp [hb] <;> ring
  rw [he] at hn
  simpa only [p86_91_D,hR,hV] using hn

theorem p91_eq7 (N : ℕ) (a b : Fin N → ℝ) (z : Fin N)
    (hz : z.val = 0) (hN : 4 ≤ N) (hb : b z ≠ 0)
    (ha : a ⟨1,by omega⟩ = a z) :
    (fun t : ℝ => p86_91_D N a b z t -
      b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2/36*t^4)
      =O[𝓝[≠] 0] (fun t : ℝ => t^6) := by
  let c : Fin N → ℝ := fun j => a j-a z
  let X := p86_final_Rjet N c b z
  have hc : c z = 0 := by simp [c]
  have hc1 : c ⟨1,by omega⟩ = 0 := by simp [c,ha]
  let A := (b z)^4*b ⟨1,by omega⟩^2*(c ⟨2,by omega⟩)^2/36
  have hj (k : ℕ) (hk : k ≤ 6) : X k 0 =
      if k = 6 then 720*A else 0 := by
    unfold X
    rw [p91_residual_transfer N c b z hz hN hc k hk,hc1,p91_initial_six _ _ _ _ _ k hk]
    split <;> simp [A] <;> ring
  have hh := p91_even_expansion X (p86_final_Rjet_step N c b z)
    (by intro t; simp only [X,p86_final_Rjet_zero,p86_R_residual_even]) 3
    (by intro k hk; rw [hj k (by omega)]; simp [show k ≠ 6 by omega])
  have hr : (fun t : ℝ => p86_R_residual N c b z t - A*t^6)
      =O[𝓝 0] (fun t : ℝ => t^8) := by
    have he : X 6 0 / (720:ℝ) = A := by rw [hj 6 (by omega)]; norm_num
    norm_num at hh
    rw [he] at hh
    simpa only [X,p86_final_Rjet_zero] using hh
  have hn := p86_M_normalize (p86_R_residual N c b z)
    (fun t => krylovVarianceAt N c b t (p86_G_e0 z)) (b z) A 4 hb hr
    (p86_J_variance_expansion N c b z hz (by omega))
  have hs : (fun j => c j + a z) = a := by funext j; simp [c]
  have hR (t : ℝ) := p86_gauge_residual N c b (a z) t z
  have hV (t : ℝ) := p86_gauge_variance N c b (a z) t (p86_G_e0 z)
  simp only [hs] at hR hV
  have he : A/(b z)^4 = b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2/36 := by
    unfold A c
    field_simp [hb] <;> ring
  rw [he] at hn
  simpa only [p86_91_D,hR,hV] using hn

theorem p86_theorem91_original (N : ℕ) (a b : Fin N → ℝ) (r : ℕ)
    (z : Fin N) (hz : z.val = 0) (hN : r+3 < N)
    (hb : ∀ j : ℕ, 1 ≤ j → j ≤ r+3 → 0 < p86_paper_b N b j) :
    (p86_91_D N a b z =O[𝓝[≠] 0] (fun t : ℝ => t^(2*r+8))) ↔
      (∀ j : Fin N, j.val ≤ r+3 → a j = a z) ∧
      (∀ l ≤ r, p86_paper_omega N b l = 0) := by
  have h4 : 4 ≤ N := by omega
  have hz0 : (⟨0,by omega⟩ : Fin N) = z := Fin.ext hz.symm
  have hb1 : b z ≠ 0 := by
    have h := hb 1 (by omega) (by omega)
    simpa [p86_paper_b,p86_3c_edge,show 1 < N by omega,hz0] using h.ne'
  have hb2 : b ⟨1,by omega⟩ ≠ 0 := by
    have h := hb 2 (by omega) (by omega)
    simpa [p86_paper_b,p86_3c_edge,show 2 < N by omega] using h.ne'
  constructor
  · intro hD
    have h6 := p86_91_extract _ _ 2 (2*r+8) (by omega) hD (p91_eq6 N a b z hz h4 hb1)
    have ha1 : a ⟨1,by omega⟩ = a z := by
      have hh : (a ⟨1,by omega⟩-a z)^2 = 0 := by linarith
      exact sub_eq_zero.mp (pow_eq_zero hh)
    have h7 := p86_91_extract _ _ 4 (2*r+8) (by omega) hD (p91_eq7 N a b z hz h4 hb1 ha1)
    have ha2 : a ⟨2,by omega⟩ = a z := by
      have hh : b ⟨1,by omega⟩^2*(a ⟨2,by omega⟩-a z)^2 = 0 := by linarith
      exact sub_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 hb2)))
    apply p86_91_necessary_from_prefix N a b r z hz hN hb _ hD
    intro j hj
    rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with h | h | h
    · exact congrArg a (Fin.ext (h.trans hz.symm))
    · exact (congrArg a (show j = ⟨1,by omega⟩ from Fin.ext h)).trans ha1
    · exact (congrArg a (show j = ⟨2,by omega⟩ from Fin.ext h)).trans ha2
  · rintro ⟨ha,hw⟩
    exact p86_91_sufficient N a b r z hz hN hb ha hw

#print axioms p91_initial_four
#print axioms p91_initial_six
#print axioms p91_real_pair_transfer
#print axioms p91_residual_transfer
#print axioms p91_even_expansion
#print axioms p91_eq6
#print axioms p91_eq7
#print axioms p86_theorem91_original
end
end Lanzarini
