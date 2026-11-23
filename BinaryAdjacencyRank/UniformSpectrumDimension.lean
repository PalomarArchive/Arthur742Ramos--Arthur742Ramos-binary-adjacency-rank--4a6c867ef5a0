module

public import BinaryAdjacencyRank.UniformSpectrumErrors

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- A pointwise uniform bound for the dimension contribution to the loss,
using only the cubic rank regime and an O(F²) stage bound. -/
theorem spectrum_dimension_error_le (n t : ℕ) (z F A : ℝ)
    (hz : 2 ≤ z) (hlog : 1 ≤ Real.log z) (hF : 1 ≤ F)
    (hcubic : F ^ 3 ≤ Real.log z) (hA : 0 ≤ A)
    (hdim : (n : ℝ) ≤ z * F) (ht : (t : ℝ) < 3 + A * F ^ 2) :
    (((t : ℝ) + 1) * Real.log (n + 2)) * F / z ≤
      (3 * (4 + A)) * (Real.log z) ^ 4 / z := by
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hFcube : F ≤ F ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hF (show 1 ≤ 3 by decide)
  have hFlog : F ≤ Real.log z := hFcube.trans hcubic
  have hlogz : Real.log z ≤ z := (Real.log_le_sub_one_of_pos hzpos).trans (by linarith)
  have hFz : F ≤ z := hFlog.trans hlogz
  have hnsq : (n : ℝ) ≤ z ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hFz hzpos.le
    nlinarith only [hdim, hm]
  have hzsq : (4 : ℝ) ≤ z ^ 2 := by
    have hh := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) hz
    nlinarith only [hh]
  have hcube : z ^ 2 + 2 ≤ z ^ 3 := by
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ z - 1 by linarith) (sq_nonneg z)
    nlinarith only [hm, hzsq]
  have hlogn : Real.log (n + 2 : ℝ) ≤ 3 * Real.log z := by
    have hnum : (n : ℝ) + 2 ≤ z ^ 3 := by linarith only [hnsq, hcube]
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < n + 2) hnum
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  have hsqF : F ^ 2 ≤ (Real.log z) ^ 2 := by
    have hh := mul_self_le_mul_self hFpos.le hFlog
    nlinarith only [hh]
  have hsqlog : (1 : ℝ) ≤ (Real.log z) ^ 2 := by
    have hh := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hlog
    nlinarith only [hh]
  have htbound : (t : ℝ) + 1 ≤ (4 + A) * (Real.log z) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsqF hA
    nlinarith only [ht, hm, hsqlog]
  have hDnonneg : 0 ≤ Real.log (n + 2 : ℝ) := Real.log_nonneg (by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith)
  have hterm := mul_le_mul htbound hlogn hDnonneg (by positivity)
  have hfull := mul_le_mul hterm hFlog hFpos.le (by positivity)
  apply div_le_div_of_nonneg_right _ hzpos.le
  nlinarith only [hfull]

/-- The dimension contribution is uniformly negligible relative to z/F. -/
theorem eventually_uniform_dimension_error_lt (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ (F : ℝ) (n t : ℕ), 1 ≤ F → F ^ 3 ≤ Real.log z →
      (n : ℝ) ≤ z * F → (t : ℝ) < 3 + A * F ^ 2 →
      (((t : ℝ) + 1) * Real.log (n + 2)) * F / z < ε := by
  have hlog : ∀ᶠ z : ℝ in atTop, 1 ≤ Real.log z :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_polylog_error_lt (3 * (4 + A)) 4 ε hε,
    eventually_ge_atTop (2 : ℝ), hlog] with z hz hz₂ hlogz
  intro F n t hF hcubic hdim ht
  exact (spectrum_dimension_error_le n t z F A hz₂ hlogz hF hcubic hA hdim ht).trans_lt hz

end BinaryAdjacencyRank
