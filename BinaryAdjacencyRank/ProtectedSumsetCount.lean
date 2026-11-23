module
public import BinaryAdjacencyRank.Foundations
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- The complete forbidden protected sumset has at most 2^dim(D)|S|^2 points. -/
theorem protected_double_sumset_card_bound {E : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup E] [Module (ZMod 2) E]
    (D : Submodule (ZMod 2) E) (S : Finset E) :
    (((D : Set E).toFinset + S + S).card) ≤
      2 ^ Module.finrank (ZMod 2) D * S.card ^ 2 := by
  classical
  have hD : (D : Set E).toFinset.card = 2 ^ Module.finrank (ZMod 2) D := by
    rw [Set.toFinset_card]
    change Fintype.card D = 2 ^ Module.finrank (ZMod 2) D
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := D), ZMod.card]
  calc
    _ ≤ ((D : Set E).toFinset + S).card * S.card := Finset.card_add_le
    _ ≤ ((D : Set E).toFinset.card * S.card) * S.card :=
      Nat.mul_le_mul_right _ Finset.card_add_le
    _ = _ := by rw [hD]; ring
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- Explicit finite absorption of the generic-packet union budget. -/
theorem packet_exception_exponential_budget (m B : ℕ) (A u z : ℝ)
    (hB : (B : ℝ) ≤ Real.exp A)
    (hbudget : (m : ℝ) * Real.log 2 + A ≤ u * z / 2) :
    (2 : ℝ) ^ m * B * Real.exp (-u * z) ≤ Real.exp (-u * z / 2) := by
  have hpow : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hpow]
  calc
    _ ≤ Real.exp ((m : ℝ) * Real.log 2) * Real.exp A * Real.exp (-u * z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((m : ℝ) * Real.log 2 + A - u * z) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hbudget])
end BinaryAdjacencyRank
