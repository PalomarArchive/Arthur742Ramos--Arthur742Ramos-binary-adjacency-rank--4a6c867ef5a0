module

public import BinaryAdjacencyRank.StatementDefinitions

public import BinaryAdjacencyRank.DualityGrowth

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

set_option maxHeartbeats 200000

theorem dualityStoppingQ_pos (η : ℝ) (hη : 0 < η) (n : ℕ) (K : ℝ) (hK : 0 < K) (t : ℕ) :
    0 < dualityStoppingQ η n K t := by
  unfold dualityStoppingQ dualityBiasThreshold
  positivity

theorem dualityStoppingR_pos (η : ℝ) (hη : 0 < η) (n : ℕ) (K : ℝ) (hK : 0 < K) (t : ℕ) :
    0 < dualityStoppingR η n K t := by
  have := dualityStoppingQ_pos η hη n K hK t
  unfold dualityStoppingR
  positivity

theorem dualityRowFraction_pos (η : ℝ) (hη : 0 < η) (n : ℕ) (K : ℝ) (hK : 0 < K) (t : ℕ) :
    0 < dualityRowFraction η n K t := by
  have := dualityStoppingQ_pos η hη n K hK t
  have := dualityStoppingR_pos η hη n K hK t
  unfold dualityRowFraction
  positivity

theorem dualityColumnFraction_pos (η : ℝ) (hη : 0 < η) (n : ℕ) (K : ℝ) (hK : 0 < K) (t : ℕ) :
    0 < dualityColumnFraction η n K t := by
  have := dualityStoppingR_pos η hη n K hK t
  have := dualityBiasThreshold_pos (η / 2) (by positivity : 0 < η / 2) t
  unfold dualityColumnFraction
  positivity

/-- Exact logarithm of the terminal bias threshold. -/
theorem log_dualityBiasThreshold_half (η : ℝ) (hη : 0 < η) (t : ℕ) :
    Real.log (dualityBiasThreshold (η / 2) t) =
      Real.log 2 - (2 : ℝ) ^ t * Real.log (4 / η) := by
  have heq : η / 2 / 2 = η / 4 := by ring
  have hn : η / 4 ≠ 0 := by positivity
  rw [dualityBiasThreshold, heq, Real.log_mul (by norm_num) (pow_ne_zero _ hn), Real.log_pow]
  rw [Real.log_div (by norm_num) hη.ne']
  rw [Real.log_div hη.ne' (by norm_num)]
  push_cast
  ring

/-- Logarithmic expansion of the row fraction with independent scalar
parameters. Keeping the factors independent avoids expansion of high powers. -/
theorem neg_log_row_fraction_formula (η d Q R : ℝ) (hη : 0 < η) (hd : 0 < d)
    (hQ : 0 < Q) (hR : 0 < R) (t : ℕ) :
    -Real.log (((η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
      ((η / 4) ^ (2 ^ (t + 1)) / d ^ t)) / 2) =
      9 * Real.log 2 - Real.log η + Real.log Q + 12 * Real.log R -
        (2 : ℝ) ^ (t + 1) * Real.log (η / 4) + (t : ℝ) * Real.log d := by
  have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]; norm_num
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
    Real.log_one, Nat.cast_ofNat, h128]
  push_cast
  ring

/-- Logarithmic expansion of the column fraction with independent factors. -/
theorem neg_log_column_fraction_formula (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) (t : ℕ) :
    -Real.log ((τ ^ 2 / (4 * R ^ (12 : ℕ))) / (2 ^ t : ℝ)) =
      (2 + (t : ℝ)) * Real.log 2 + 12 * Real.log R - 2 * Real.log τ := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow, Nat.cast_ofNat, h4]
  ring

/-- Exact logarithm of the terminal energy parameter. -/
theorem log_dualityStoppingQ (η : ℝ) (hη : 0 < η) (n : ℕ)
    (K : ℝ) (hK : 0 < K) (t : ℕ) :
    Real.log (dualityStoppingQ η n K t) =
      2 * Real.log (n + 1) - 2 * Real.log 2 +
        2 * (2 : ℝ) ^ t * Real.log (4 / η) + Real.log K := by
  have hτ := dualityBiasThreshold_pos (η / 2) (by positivity : 0 < η / 2) t
  unfold dualityStoppingQ
  rw [Real.log_mul (by positivity) hK.ne', Real.log_pow,
    Real.log_div (by positivity) hτ.ne', log_dualityBiasThreshold_half η hη t]
  norm_num
  ring

/-- Exact logarithm of the terminal doubling parameter. -/
theorem log_dualityStoppingR (η : ℝ) (hη : 0 < η) (n : ℕ)
    (K : ℝ) (hK : 0 < K) (t : ℕ) :
    Real.log (dualityStoppingR η n K t) =
      14 * Real.log 2 + 6 * Real.log (dualityStoppingQ η n K t) := by
  have hQ := dualityStoppingQ_pos η hη n K hK t
  unfold dualityStoppingR
  rw [Real.log_mul (by positivity) (pow_ne_zero _ hQ.ne'), Real.log_pow, Real.log_pow]
  norm_num

/-- Exact negative logarithm of the row fraction. -/
theorem neg_log_dualityRowFraction (η : ℝ) (hη : 0 < η) (n : ℕ)
    (K : ℝ) (hK : 0 < K) (t : ℕ) :
    -Real.log (dualityRowFraction η n K t) =
      29 * Real.log 2 + (146 + (t : ℝ)) * Real.log (n + 1) +
        (148 * (2 : ℝ) ^ t + 1) * Real.log (4 / η) + 73 * Real.log K := by
  rw [dualityRowFraction, neg_log_row_fraction_formula η (n + 1) _ _ hη (by positivity)
    (dualityStoppingQ_pos η hη n K hK t) (dualityStoppingR_pos η hη n K hK t),
    log_dualityStoppingR η hη n K hK t, log_dualityStoppingQ η hη n K hK t]
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [Real.log_div hη.ne' (by norm_num), Real.log_div (by norm_num) hη.ne', h4, pow_succ]
  ring

/-- Exact negative logarithm of the physical-column fraction. -/
theorem neg_log_dualityColumnFraction (η : ℝ) (hη : 0 < η) (n : ℕ)
    (K : ℝ) (hK : 0 < K) (t : ℕ) :
    -Real.log (dualityColumnFraction η n K t) =
      (24 + (t : ℝ)) * Real.log 2 + 144 * Real.log (n + 1) +
        146 * (2 : ℝ) ^ t * Real.log (4 / η) + 72 * Real.log K := by
  rw [dualityColumnFraction, neg_log_column_fraction_formula _ _
    (dualityBiasThreshold_pos (η / 2) (by positivity : 0 < η / 2) t)
    (dualityStoppingR_pos η hη n K hK t), log_dualityStoppingR η hη n K hK t,
    log_dualityStoppingQ η hη n K hK t, log_dualityBiasThreshold_half η hη t]
  ring

/-- A single explicit logarithmic loss bounds both fractions. This has the
same dependence on the growth factor, bias and dimension as the estimate
used in Section 2.1 of the manuscript. -/
theorem duality_neg_logs_le (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (n : ℕ)
    (K : ℝ) (hK : 1 ≤ K) (t : ℕ) :
    -Real.log (dualityRowFraction η n K t) ≤ dualityLogLoss η n K t ∧
      -Real.log (dualityColumnFraction η n K t) ≤ dualityLogLoss η n K t := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hDpos : (0 : ℝ) < n + 1 := by positivity
  have hD : Real.log (n + 1 : ℝ) ≤ Real.log (n + 2 : ℝ) :=
    Real.log_le_log hDpos (by linarith)
  have h2 : Real.log (2 : ℝ) ≤ Real.log (n + 2 : ℝ) :=
    Real.log_le_log (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hL : 0 ≤ Real.log (4 / η) := Real.log_nonneg
    ((le_div_iff₀ hη₀).mpr (by linarith))
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  have hD₂ : 0 ≤ Real.log (n + 2 : ℝ) := hlog2.trans h2
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hT : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hB : 0 ≤ ((t : ℝ) + 1) * Real.log (n + 2 : ℝ) := by positivity
  have hTL : 0 ≤ (2 : ℝ) ^ t * Real.log (4 / η) := by positivity
  have hsmall : Real.log (2 : ℝ) ≤ ((t : ℝ) + 1) * Real.log (n + 2 : ℝ) := by
    nlinarith only [h2, mul_nonneg ht hD₂]
  have hDsmall : Real.log (n + 1 : ℝ) ≤ ((t : ℝ) + 1) * Real.log (n + 2 : ℝ) := by
    nlinarith only [hD, mul_nonneg ht hD₂]
  have hDlarge : (146 + (t : ℝ)) * Real.log (n + 1 : ℝ) ≤
      146 * ((t : ℝ) + 1) * Real.log (n + 2 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 146 + t)
    nlinarith only [hm, mul_nonneg ht hD₂]
  have hLlarge : (148 * (2 : ℝ) ^ t + 1) * Real.log (4 / η) ≤
      149 * (2 : ℝ) ^ t * Real.log (4 / η) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hT) hL]
  have h2large : (24 + (t : ℝ)) * Real.log 2 ≤
      24 * ((t : ℝ) + 1) * Real.log (n + 2 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 24 + t)
    nlinarith only [hm, mul_nonneg ht hD₂]
  rw [neg_log_dualityRowFraction η hη₀ n K hKpos t,
    neg_log_dualityColumnFraction η hη₀ n K hKpos t]
  unfold dualityLogLoss
  constructor
  · nlinarith only [hDlarge, hLlarge, hsmall, hB, hTL, hlogK]
  · nlinarith only [h2large, hDsmall, hB, hTL, hlogK]

/-- Both retained fractions are at least exp(-H), with H the single explicit
loss above. The statement covers repeated physical columns without a further
multiplicity factor. -/
theorem duality_fractions_ge_exp (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1) (n : ℕ)
    (K : ℝ) (hK : 1 ≤ K) (t : ℕ) :
    Real.exp (-dualityLogLoss η n K t) ≤ dualityRowFraction η n K t ∧
      Real.exp (-dualityLogLoss η n K t) ≤ dualityColumnFraction η n K t := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  obtain ⟨hrow, hcol⟩ := duality_neg_logs_le η hη₀ hη₁ n K hK t
  constructor
  · rw [← Real.exp_log (dualityRowFraction_pos η hη₀ n K hKpos t)]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log (dualityColumnFraction_pos η hη₀ n K hKpos t)]
    exact Real.exp_le_exp.mpr (by linarith)

end BinaryAdjacencyRank
