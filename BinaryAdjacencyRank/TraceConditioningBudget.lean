module

public import BinaryAdjacencyRank.FiniteTraceCellLemma

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Conditioning costs at most 2|D| once the relative mass error is at
most one half. With bank cost 2P, n+log(4P) is a valid exponential budget. -/
theorem trace_conditioning_budget (n : ℕ) (P ε : ℝ) (hP : 1 ≤ P) (hε : ε ≤ 1 / 2) :
    0 ≤ (n : ℝ) + Real.log (4 * P) ∧
      (2 : ℝ) ^ n / (1 - ε) * (2 * P) ≤ Real.exp ((n : ℝ) + Real.log (4 * P)) := by
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hden : 0 < 1 - ε := by linarith only [hε]
  have hlog : 0 ≤ Real.log (4 * P) := Real.log_nonneg (by linarith only [hP])
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hexp n
  have hpow' : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    simpa only [← Real.exp_nat_mul, mul_one] using hpow
  have hquot : (2 : ℝ) ^ n / (1 - ε) ≤ 2 * (2 : ℝ) ^ n := by
    apply (div_le_iff₀ hden).mpr
    have hh := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    nlinarith only [hh]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (2 * (2 : ℝ) ^ n) * (2 * P) := mul_le_mul_of_nonneg_right hquot (by positivity)
    _ = (4 * P) * (2 : ℝ) ^ n := by ring
    _ ≤ (4 * P) * Real.exp n := mul_le_mul_of_nonneg_left hpow' (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < 4 * P), mul_comm]

end BinaryAdjacencyRank
