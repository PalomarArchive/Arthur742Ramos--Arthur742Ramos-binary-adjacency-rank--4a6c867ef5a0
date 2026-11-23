module
public import BinaryAdjacencyRank.UniformSourceLogBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Any fixed terminal-depth constant is absorbed in a small power of
regular order, uniformly over all source rank factors. -/
theorem eventually_uniform_registered_dimension (C b : ℝ) (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ z s : ℝ,
      Real.exp ((1-b)*Real.log r) ≤ z → s ≤ C*(r*Real.log r/z) →
      s ≤ Real.exp ((1/100 : ℝ)*Real.log r) := by
  filter_upwards [eventually_log_power_margin 1 (1/1000) (by norm_num),
    eventually_constant_power_margin C (1/200) (1/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (0:ℝ)]
    with r hpoly hC hL hr
  intro z s hz hs
  have hzpos : 0 < z := (Real.exp_pos _).trans_le hz
  have hratio := power_scale_quotient_bound r r z 1 (1-b) (by rw [one_mul,Real.exp_log hr]) hz hr.le
  have hbL := mul_le_mul_of_nonneg_right hb (show 0 ≤ Real.log r by linarith only [hL])
  have hrecord : r*Real.log r/z ≤ Real.exp ((1/200 : ℝ)*Real.log r) := by
    calc
      _ = (r/z)*Real.log r := by ring
      _ ≤ Real.exp ((1-(1-b))*Real.log r)*Real.exp ((1/1000 : ℝ)*Real.log r) :=
        mul_le_mul hratio (by simpa only [pow_one] using hpoly) (by linarith only [hL]) (Real.exp_pos _).le
      _ = Real.exp ((b+1/1000)*Real.log r) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hbL,hL])
  by_cases hC₀ : 0 ≤ C
  · exact hs.trans ((mul_le_mul_of_nonneg_left hrecord hC₀).trans hC)
  · have hn : C*(r*Real.log r/z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC₀) (by positivity)
    exact (hs.trans hn).trans (Real.exp_pos _).le
end BinaryAdjacencyRank
