module
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- A sublinear protected trace and the canonical small spectrum leave
an exponentially small exceptional-center probability after atom union. -/
theorem eventually_protected_spectrum_exception_budget :
    ∀ᶠ z : ℝ in atTop, ∀ n s κ : ℝ,
      n ≤ Real.exp ((9/10:ℝ)*Real.log z) →
      s ≤ Real.exp (κ*z) → κ ≤ 1/10 →
      Real.exp (n*Real.log 2)*s*Real.exp (-(1/2:ℝ)*z) ≤ Real.exp (-z/4) := by
  filter_upwards [eventually_uniform_power_comparison (9/10) 1 (1/10) (by norm_num) (by norm_num),
    eventually_gt_atTop (0:ℝ)] with z hcompare hz
  intro n s κ hn hs hκ
  have hnsmall : n ≤ z/10 := by
    have hh := hcompare n z hn (by rw [one_mul,Real.exp_log hz])
    linarith only [hh]
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh
    exact hh
  have hnlog : n*Real.log 2 ≤ z/10 := by
    by_cases hn₀ : 0 ≤ n
    · exact (mul_le_mul_of_nonneg_left hlog2 hn₀).trans (by simpa only [mul_one] using hnsmall)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn₀) (Real.log_nonneg (by norm_num))).trans (by positivity)
  calc
    _ ≤ Real.exp (n*Real.log 2)*Real.exp (κ*z)*Real.exp (-(1/2:ℝ)*z) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (n*Real.log 2+κ*z-(1/2:ℝ)*z) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_right hκ hz.le
      nlinarith only [hnlog,hh,hz])
end BinaryAdjacencyRank
