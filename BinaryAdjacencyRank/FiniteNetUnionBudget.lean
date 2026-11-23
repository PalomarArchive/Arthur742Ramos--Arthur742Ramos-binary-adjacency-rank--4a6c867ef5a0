module

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A constant multiple of dimension absorbs the volumetric net size and
both empirical failure probabilities, uniformly in the dimension. -/
theorem finite_net_exponential_union_budget (B : ℝ) (hB : 1 ≤ B)
    (d N : ℕ) (hd : 1 ≤ d)
    (hN : (384 * (Real.log B + 1)) * (d : ℝ) ≤ N) :
    B ^ d * (2 * Real.exp (-(N : ℝ) / 192)) < 1 := by
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hprod : 0 ≤ (d : ℝ) * Real.log B := by positivity
  have hexponent : (d : ℝ) * Real.log B - (N : ℝ) / 192 ≤ -2 := by
    nlinarith only [hN, hprod, hdR]
  have hpow : B ^ d = Real.exp ((d : ℝ) * Real.log B) := by
    rw [Real.exp_nat_mul, Real.exp_log hBpos]
  have hsmall : 2 * Real.exp (-2 : ℝ) < 1 := by
    have hh : (2 : ℝ) < Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_neg, ← one_div, mul_one_div]
    exact (div_lt_one (Real.exp_pos _)).mpr hh
  calc
    _ = 2 * Real.exp ((d : ℝ) * Real.log B - (N : ℝ) / 192) := by
      rw [hpow, show -(N : ℝ) / 192 = -((N : ℝ) / 192) by ring,
        mul_left_comm, ← Real.exp_add]
      congr 2
    _ ≤ 2 * Real.exp (-2 : ℝ) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by norm_num)
    _ < _ := hsmall

end BinaryAdjacencyRank
