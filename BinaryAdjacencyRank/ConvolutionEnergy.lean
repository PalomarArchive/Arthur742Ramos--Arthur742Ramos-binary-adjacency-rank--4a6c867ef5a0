module

public import BinaryAdjacencyRank.ConvolutionMass

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A probability weight has strictly positive counting squared norm. -/
theorem probability_squared_norm_pos {E : Type*} [Fintype E]
    (μ : E → ℝ) (hmass : ∑ x, μ x = 1) : 0 < ∑ x : E, μ x ^ 2 := by
  have hl := probability_squared_norm_lower μ hmass
  by_contra! h
  have hh := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ Fintype.card E by positivity) h
  linarith only [hl, hh]

/-- The normalized counting squared norm is at least one, and its logarithm
is between zero and the logarithm of the ambient cardinality. -/
theorem probability_energy_bounds {E : Type*} [Fintype E] [Nonempty E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1) :
    0 ≤ Real.log ((Fintype.card E : ℝ) * ∑ x : E, μ x ^ 2) ∧
      Real.log ((Fintype.card E : ℝ) * ∑ x : E, μ x ^ 2) ≤ Real.log (Fintype.card E) := by
  have hl := probability_squared_norm_lower μ hmass
  have hu := probability_squared_norm_le_one μ hμ hmass
  have hQ : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  refine ⟨Real.log_nonneg hl, ?_⟩
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one hl)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hQ.le

/-- The exact energy drop at a doubling step. The quotient K is at least
one by convolution contraction; no flattening inequality is assumed. -/
theorem counting_doubling_energy_drop {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1) :
    let A := ∑ x : E, μ x ^ 2
    let B := ∑ x : E, countingConvolution μ μ x ^ 2
    1 ≤ A / B ∧
      Real.log ((Fintype.card E : ℝ) * B) =
        Real.log ((Fintype.card E : ℝ) * A) - Real.log (A / B) := by
  have hc : ∑ x, countingConvolution μ μ x = 1 := by rw [sum_countingConvolution, hmass, one_mul]
  have hA := probability_squared_norm_pos μ hmass
  have hB := probability_squared_norm_pos (countingConvolution μ μ) hc
  have hQ : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  refine ⟨(one_le_div hB).mpr (countingConvolution_squared_norm_le μ μ hμ hmass), ?_⟩
  rw [Real.log_mul hQ.ne' hB.ne', Real.log_mul hQ.ne' hA.ne', Real.log_div hA.ne' hB.ne']
  ring

end BinaryAdjacencyRank
