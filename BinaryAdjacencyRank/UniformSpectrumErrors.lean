module

public import BinaryAdjacencyRank.SpectrumParameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Fixed powers of log z divided by z tend to zero. The coefficient and
power are fixed before the common eventual threshold is chosen. -/
theorem eventually_polylog_error_lt (B : ℝ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, B * (Real.log z) ^ k / z < ε := by
  have hpow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) 1 (by norm_num)
  have ht : Tendsto (fun z : ℝ => B * ((Real.log z) ^ k * Real.exp (-Real.log z)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, neg_mul, one_mul, mul_zero] using
      (hpow.comp Real.tendsto_log_atTop).const_mul B
  filter_upwards [ht.eventually_lt_const hε, eventually_gt_atTop (0 : ℝ)] with z hz hzpos
  simpa only [Real.exp_neg, Real.exp_log hzpos, div_eq_mul_inv, mul_assoc] using hz

/-- A geometric-in-F² loss is negligible compared with z/F uniformly over
the entire cubic regime. No fixed-F limit is substituted for uniformity. -/
theorem eventually_uniform_geometric_error_lt (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z →
      Real.exp (C * F ^ 2) * F / z < ε := by
  have hpow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (3 / 4) (by norm_num)
  have ht : Tendsto (fun z : ℝ => Real.exp (16 * C ^ 3) *
      (Real.log z * Real.exp (-(3 / 4) * Real.log z))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, mul_zero] using
      (hpow.comp Real.tendsto_log_atTop).const_mul (Real.exp (16 * C ^ 3))
  filter_upwards [ht.eventually_lt_const hε, eventually_gt_atTop (0 : ℝ)] with z hz hzpos
  intro F hF hcubic
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hFcube : F ≤ F ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hF (show 1 ≤ 3 by decide)
  have hFlog : F ≤ Real.log z := hFcube.trans hcubic
  have hbound := exp_quadratic_le_of_cubic F C z hFpos.le hC hcubic
  have hmul := mul_le_mul hbound hFlog hFpos.le (by positivity)
  have hdiv := div_le_div_of_nonneg_right hmul hzpos.le
  have hform (A x : ℝ) : A * Real.exp (x / 4) * x / Real.exp x =
      A * (x * Real.exp (-(3 / 4) * x)) := by
    calc
      _ = A * x * (Real.exp (x / 4) / Real.exp x) := by ring
      _ = A * x * Real.exp (x / 4 - x) := by rw [Real.exp_sub]
      _ = _ := by
        rw [show x / 4 - x = -(3 / 4) * x by ring]
        ring
  have hformz := hform (Real.exp (16 * C ^ 3)) (Real.log z)
  rw [Real.exp_log hzpos] at hformz
  rw [hformz] at hdiv
  exact hdiv.trans_lt hz

end BinaryAdjacencyRank
