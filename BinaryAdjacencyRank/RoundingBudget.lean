module

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The explicit square-root/logarithm threshold makes the simultaneous
rounding union budget strictly smaller than one in every dimension. -/
theorem rounding_union_budget (J t : ℕ) (hJ : 0 < J) :
    let τ := Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))
    0 < τ ∧ 2 * (t : ℝ) * Real.exp (-τ ^ 2 / (4 * J)) < 1 := by
  let Q := 4 * (t : ℝ) + 4
  have ht : (0 : ℝ) ≤ t := by positivity
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hQ : 1 < Q := by dsimp [Q]; linarith only [ht]
  have hlog : 0 < Real.log Q := Real.log_pos hQ
  have hscale : 0 < 4 * (J : ℝ) * Real.log Q := by positivity
  dsimp only
  refine ⟨Real.sqrt_pos.mpr hscale, ?_⟩
  have hexponent : -(Real.sqrt (4 * (J : ℝ) * Real.log Q)) ^ 2 / (4 * J) = -Real.log Q := by
    rw [Real.sq_sqrt hscale.le]
    field_simp
  change 2 * (t : ℝ) * Real.exp (-(Real.sqrt (4 * (J : ℝ) * Real.log Q)) ^ 2 / (4 * J)) < 1
  rw [hexponent, Real.exp_neg, Real.exp_log (zero_lt_one.trans hQ), ← one_div, mul_one_div]
  apply (div_lt_one (zero_lt_one.trans hQ)).mpr
  dsimp [Q]
  linarith only [ht]

end BinaryAdjacencyRank
