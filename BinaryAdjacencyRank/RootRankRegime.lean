module

public import BinaryAdjacencyRank.UniformGraphReserve

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The literal root-form rank cutoff implies the cubic regime used in
the uniform spectrum, banks and trace-cell estimates, with its constant. -/
theorem cubic_regime_of_root_cutoff (F c z : ℝ) (hF : 0 ≤ F) (hc : 0 ≤ c)
    (hz : 1 ≤ z) (hcut : F ≤ c * (Real.log z) ^ (1 / 3 : ℝ)) :
    F ^ 3 ≤ c ^ 3 * Real.log z := by
  have hlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have hcube : ((Real.log z) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = Real.log z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog]
    norm_num
  have hh := pow_le_pow_left₀ hF hcut 3
  simpa only [mul_pow, hcube] using hh

/-- In particular every cutoff constant at most one supplies the direct
cubic inequality, rather than requiring a change to the main statement. -/
theorem cubic_regime_of_small_root_cutoff (F c z : ℝ) (hF : 0 ≤ F)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hz : 1 ≤ z)
    (hcut : F ≤ c * (Real.log z) ^ (1 / 3 : ℝ)) : F ^ 3 ≤ Real.log z := by
  have hh := cubic_regime_of_root_cutoff F c z hF hc hz hcut
  have hcub : c ^ 3 ≤ (1 : ℝ) := by simpa only [one_pow] using pow_le_pow_left₀ hc hc₁ 3
  exact hh.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hcub (Real.log_nonneg hz))

/-- Under the contradiction bound in Theorem 1 with b≤1, the regular
order is at most z². This supplies the reserve installation's polynomial
regular-order input uniformly in the varying rank factor F≥1. -/
theorem regular_order_square_of_contradiction_bound (r z b F : ℝ)
    (hz : 1 ≤ z) (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hF : 1 ≤ F)
    (hr : r ≤ z ^ (1 + b / F)) : r ≤ z ^ (2 : ℕ) := by
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hquot : b / F ≤ 1 := (div_le_iff₀ hFpos).mpr (by simpa only [one_mul] using hb₁.trans hF)
  have hpow := Real.rpow_le_rpow_of_exponent_le hz
    (by linarith only [hquot] : 1 + b / F ≤ 2)
  exact hr.trans (by simpa only [Real.rpow_two] using hpow)

end BinaryAdjacencyRank
