module
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public section
open scoped Topology
open Filter
namespace BinaryAdjacencyRank
/-- The literal source packet and reserve dimensions leave room for
both genericity and four-record entropy with the source constants. -/
theorem eventually_source_packet_generic_budgets (κ : ℝ) (hκ : κ ≤ 1/100) :
    ∀ᶠ r : ℝ in atTop, ∀ m q z : ℝ,
      m ≤ Real.exp ((51/100:ℝ)*Real.log r) →
      q ≤ Real.exp ((85/100:ℝ)*Real.log r) →
      Real.exp ((99/100:ℝ)*Real.log r) ≤ z →
      m*Real.log 2+q*Real.log 2+2*κ*z ≤ z/4 ∧
      10*Real.log r ≤ (1/2:ℝ)*z/4 := by
  filter_upwards [eventually_uniform_power_comparison (51/100) (99/100) (1/100)
      (by norm_num) (by norm_num),
    eventually_uniform_power_comparison (85/100) (99/100) (1/100)
      (by norm_num) (by norm_num),
    eventually_uniform_power_comparison (1/100) (99/100) (1/100)
      (by norm_num) (by norm_num),
    eventually_log_power_margin 1 (1/100) (by norm_num)] with r hm hq hlog hpoly
  intro m q z hmup hqup hz
  have hzm : m ≤ z/100 := by simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using hm m z hmup hz
  have hzq : q ≤ z/100 := by simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using hq q z hqup hz
  have hzL : Real.log r ≤ z/100 := by
    simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using hlog (Real.log r) z
      (by simpa only [pow_one] using hpoly) hz
  have hz₀ : 0 ≤ z := (Real.exp_pos _).le.trans hz
  have htwo : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh
    exact hh
  have htwo₀ : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hh₁ := mul_le_mul_of_nonneg_right hzm htwo₀
  have hh₂ := mul_le_mul_of_nonneg_right hzq htwo₀
  have hh₃ := mul_le_mul_of_nonneg_left htwo (div_nonneg hz₀ (by norm_num : (0:ℝ)≤100))
  have hh₄ := mul_le_mul_of_nonneg_right hκ hz₀
  constructor <;> nlinarith only [hh₁,hh₂,hh₃,hh₄,hzL,hz₀]
end BinaryAdjacencyRank
