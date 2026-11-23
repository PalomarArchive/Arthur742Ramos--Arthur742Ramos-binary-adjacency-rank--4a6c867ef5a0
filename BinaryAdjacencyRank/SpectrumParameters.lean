module

public import BinaryAdjacencyRank.DualityLogBounds
public import BinaryAdjacencyRank.DualityStage

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The bias and growth factor substitutions used in (2.3)-(2.4), with the
logarithms evaluated exactly. -/
theorem dualityLogLoss_exp (θ s : ℝ) (n t : ℕ) :
    dualityLogLoss (Real.exp (-θ)) n (Real.exp s) t =
      200 * (((t : ℝ) + 1) * Real.log (n + 2) +
        (2 : ℝ) ^ t * (Real.log 4 + θ) + s) := by
  unfold dualityLogLoss
  rw [Real.log_div (by norm_num) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  ring

/-- A quadratic can be controlled by an arbitrarily small multiple of a
cubic, uniformly over the nonnegative half-line. -/
theorem quadratic_le_cubic_scaled (F A : ℝ) (hF : 0 ≤ F) (hA : 0 < A) :
    F ^ 2 ≤ F ^ 3 / A + A ^ 2 := by
  by_cases hFA : F ≤ A
  · have hsq := mul_self_le_mul_self hF hFA
    have hcub : 0 ≤ F ^ 3 / A := by positivity
    nlinarith only [hsq, hcub]
  · have hAF : A ≤ F := (lt_of_not_ge hFA).le
    have hmul := mul_le_mul_of_nonneg_right hAF (sq_nonneg F)
    have hdiv : F ^ 2 ≤ F ^ 3 / A := (le_div_iff₀ hA).mpr (by nlinarith only [hmul])
    exact hdiv.trans (le_add_of_nonneg_right (sq_nonneg A))

/-- The cubic rank regime makes exp(CF²) at most a constant times z^(1/4).
The coefficient is explicit and the bound is uniform in F. -/
theorem exp_quadratic_le_of_cubic (F C z : ℝ) (hF : 0 ≤ F) (hC : 0 < C)
    (hcubic : F ^ 3 ≤ Real.log z) :
    Real.exp (C * F ^ 2) ≤ Real.exp (16 * C ^ 3) * Real.exp (Real.log z / 4) := by
  have hq := mul_le_mul_of_nonneg_left (quadratic_le_cubic_scaled F (4 * C) hF (by positivity)) hC.le
  have hform : C * (F ^ 3 / (4 * C) + (4 * C) ^ 2) = F ^ 3 / 4 + 16 * C ^ 3 := by
    field_simp
    ring
  rw [hform] at hq
  have harg : C * F ^ 2 ≤ 16 * C ^ 3 + Real.log z / 4 := by linarith only [hq, hcubic]
  simpa only [Real.exp_add] using Real.exp_le_exp.mpr harg

/-- The manuscript's stage count is uniformly O(F²), with an explicit
coefficient, when n≤zF and λ=c₀/F. -/
theorem dualityStage_exp_scale_lt (n : ℕ) (z F c₀ c₁ : ℝ)
    (hz : 0 < z) (hF : 0 < F) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hdim : (n : ℝ) ≤ z * F) :
    (dualityStage n (Real.exp (c₁ * (c₀ / F) * z)) : ℝ) <
      3 + F ^ 2 * Real.log 2 / (c₁ * c₀) := by
  have hs : 0 < c₁ * (c₀ / F) * z := by positivity
  have hK : 1 < Real.exp (c₁ * (c₀ / F) * z) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hs
  have ht := dualityStage_lt n _ hK
  rw [Real.log_exp] at ht
  have hquot := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdim (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le) hs.le
  have heq : z * F * Real.log 2 / (c₁ * (c₀ / F) * z) =
      F ^ 2 * Real.log 2 / (c₁ * c₀) := by
    field_simp
  rw [heq] at hquot
  linarith only [ht, hquot]

/-- The geometric stage exponent is bounded by one constant times F². -/
theorem dualityStage_log_two_le (n : ℕ) (z F c₀ c₁ : ℝ)
    (hz : 0 < z) (hF : 1 ≤ F) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hdim : (n : ℝ) ≤ z * F) :
    (dualityStage n (Real.exp (c₁ * (c₀ / F) * z)) : ℝ) * Real.log 2 ≤
      (3 * Real.log 2 + Real.log 2 ^ 2 / (c₁ * c₀)) * F ^ 2 := by
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have ht := dualityStage_exp_scale_lt n z F c₀ c₁ hz hFpos hc₀ hc₁ hdim
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hm := mul_le_mul_of_nonneg_right ht.le hlog.le
  have hsq : (1 : ℝ) ≤ F ^ 2 := by nlinarith only [hF, sq_nonneg (F - 1)]
  have hbase := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 3 * Real.log 2)
  calc
    _ ≤ (3 + F ^ 2 * Real.log 2 / (c₁ * c₀)) * Real.log 2 := hm
    _ = 3 * Real.log 2 + (Real.log 2 ^ 2 / (c₁ * c₀)) * F ^ 2 := by ring
    _ ≤ _ := by nlinarith only [hbase]

/-- Increasing the constant in the threshold exp(-C₁F²) absorbs the full
geometric stage loss. This is the key θ term in the uniform parameter choice. -/
theorem geometric_threshold_absorption (t : ℕ) (F C C₁ s w : ℝ)
    (hF : 1 ≤ F) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hstage : (t : ℝ) * Real.log 2 ≤ C * F ^ 2) (hC₁ : C + s ≤ C₁) :
    (2 : ℝ) ^ t * (w * Real.exp (-C₁ * F ^ 2)) ≤ w * Real.exp (-s) := by
  have hsq : (1 : ℝ) ≤ F ^ 2 := by nlinarith only [hF, sq_nonneg (F - 1)]
  have harg : (t : ℝ) * Real.log 2 - C₁ * F ^ 2 ≤ -s := by
    nlinarith only [hstage, mul_nonneg (sub_nonneg.mpr hC₁) (sq_nonneg F),
      mul_nonneg hs (sub_nonneg.mpr hsq)]
  calc
    _ = w * Real.exp ((t : ℝ) * Real.log 2 - C₁ * F ^ 2) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [show -C₁ * F ^ 2 = -(C₁ * F ^ 2) by ring, Real.exp_neg]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hw

end BinaryAdjacencyRank
