module

public import BinaryAdjacencyRank.ConvolutionFlattening

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The literal largest dyadic scale below sqrt(r), specified by its square
so no square-root rounding is hidden. -/
theorem exists_dyadic_square_scale (r : ℝ) (hr : 1 ≤ r) :
    ∃ k : ℕ, (2 : ℝ) ^ (2 * k) ≤ r ∧ r < 4 * (2 : ℝ) ^ (2 * k) ∧
      Real.log r / 2 - 1 ≤ (k : ℝ) := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2₁ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  let x := Real.log r / (2 * Real.log 2)
  let k := ⌊x⌋₊
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hfloor : (k : ℝ) ≤ x := Nat.floor_le hx
  have hfloor' : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hupper : (2 * (k : ℝ)) * Real.log 2 ≤ Real.log r := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * Real.log 2)).mp hfloor
    nlinarith only [hh]
  have hlower : Real.log r < (2 * ((k : ℝ) + 1)) * Real.log 2 := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 2 * Real.log 2)).mp hfloor'
    nlinarith only [hh]
  have hpow (n : ℕ) : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [hpow, ← Real.exp_log hrpos]
    apply Real.exp_le_exp.mpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hupper
  · have hh := Real.exp_lt_exp.mpr hlower
    rw [Real.exp_log hrpos] at hh
    have heq : Real.exp ((2 * ((k : ℝ) + 1)) * Real.log 2) = 4 * (2 : ℝ) ^ (2 * k) := by
      rw [hpow]
      have harg : (2 * ((k : ℝ) + 1)) * Real.log 2 =
          (2 * Real.log 2) + ((2 * k : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num [two_mul, Real.exp_add, Real.exp_log]
    exact hh.trans_eq heq
  · have hfac : (2 * ((k : ℝ) + 1)) * Real.log 2 ≤ 2 * ((k : ℝ) + 1) := by
      have hh := mul_le_mul_of_nonneg_left hlog2₁ (by positivity : 0 ≤ 2 * ((k : ℝ) + 1))
      simpa only [mul_one] using hh
    linarith only [hlower, hfac]

end BinaryAdjacencyRank
