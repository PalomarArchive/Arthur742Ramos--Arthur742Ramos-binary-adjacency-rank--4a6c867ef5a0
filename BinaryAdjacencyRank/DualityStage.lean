module

public import BinaryAdjacencyRank.StatementDefinitions

public import BinaryAdjacencyRank.DualityGrowth
public import Mathlib.Algebra.Order.Floor.Ring

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- This explicit stage always exceeds the ambient growth threshold. -/
theorem dualityStage_power (m n : ℕ) (hmn : m ≤ n) (K : ℝ) (hK : 1 < K) :
    (2 : ℝ) ^ m < K ^ dualityStage n K := by
  have hKpos : 0 < K := zero_lt_one.trans hK
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hceil : (n : ℝ) * Real.log 2 / Real.log K ≤
      (⌈(n : ℝ) * Real.log 2 / Real.log K⌉₊ : ℝ) := Nat.le_ceil _
  have hratio : (n : ℝ) * Real.log 2 / Real.log K < (dualityStage n K : ℝ) := by
    unfold dualityStage
    push_cast
    linarith
  have hstrict : (n : ℝ) * Real.log 2 < (dualityStage n K : ℝ) * Real.log K :=
    (div_lt_iff₀ hlogK).mp hratio
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hlog : (m : ℝ) * Real.log 2 < (dualityStage n K : ℝ) * Real.log K :=
    (mul_le_mul_of_nonneg_right hmnR (Real.log_pos (by norm_num)).le).trans_lt hstrict
  calc
    (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ < Real.exp ((dualityStage n K : ℝ) * Real.log K) := Real.exp_lt_exp.mpr hlog
    _ = K ^ dualityStage n K := by rw [Real.exp_nat_mul, Real.exp_log hKpos]

/-- The ceiling costs fewer than three extra stages. This finite estimate is
what bounds the geometric loss by an exponential in F² in Section 2.1. -/
theorem dualityStage_lt (n : ℕ) (K : ℝ) (hK : 1 < K) :
    (dualityStage n K : ℝ) < 3 + (n : ℝ) * Real.log 2 / Real.log K := by
  have hnonneg : 0 ≤ (n : ℝ) * Real.log 2 / Real.log K := by
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.log_pos (by norm_num)).le)
      (Real.log_pos hK).le
  have hceil := Nat.ceil_lt_add_one hnonneg
  unfold dualityStage
  push_cast
  linarith

end BinaryAdjacencyRank
