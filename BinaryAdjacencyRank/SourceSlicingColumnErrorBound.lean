module
public import BinaryAdjacencyRank.UniformSlicingParameters
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The two literal half-group deviations and the residual bias fit a
single absolute square-root column error. -/
theorem source_slicing_column_error_bound (ell a b L : ℝ) (hell : 1 ≤ ell)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = ell) (hL : 1 ≤ L) :
    4*Real.sqrt (a*L)+4*Real.sqrt (b*L)+1 ≤ 9*Real.sqrt (ell*L) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have ha' : a*L ≤ ell*L := mul_le_mul_of_nonneg_right (by linarith only [hab,hb]) hL₀
  have hb' : b*L ≤ ell*L := mul_le_mul_of_nonneg_right (by linarith only [hab,ha]) hL₀
  have h₁ := Real.sqrt_le_sqrt ha'
  have h₂ := Real.sqrt_le_sqrt hb'
  have hprod : 1 ≤ ell*L := by
    have hh := mul_le_mul hell hL (by norm_num : (0:ℝ) ≤ 1) (by linarith only [hell] : 0 ≤ ell)
    simpa only [one_mul] using hh
  have h₃ : 1 ≤ Real.sqrt (ell*L) := Real.one_le_sqrt.mpr hprod
  linarith only [h₁,h₂,h₃]
end BinaryAdjacencyRank
