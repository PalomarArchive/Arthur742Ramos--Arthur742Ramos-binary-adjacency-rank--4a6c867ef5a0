module
public import BinaryAdjacencyRank.UniformSourceLogBudgets
public section
open scoped Topology
open Filter
namespace BinaryAdjacencyRank
/-- A fixed multiple of the actual registered depth remains below the
source one-percent power threshold. -/
theorem eventually_source_scaled_record_budget (C b : ℝ) (hC : 0 ≤ C)
    (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ z : ℝ,
      Real.exp ((1-b)*Real.log r) ≤ z →
      C*(r*Real.log r/z) ≤ Real.exp ((1/100:ℝ)*Real.log r) := by
  filter_upwards [eventually_log_power_margin 1 (1/200) (by norm_num),
    eventually_constant_power_margin C (6/1000) (1/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r hpoly hconstant hL hr
  intro z hz
  have hratio := power_scale_quotient_bound r r z 1 (1-b)
    (by rw [one_mul,Real.exp_log hr]) hz hr.le
  rw [show (1:ℝ)-(1-b)=b by ring] at hratio
  have hstar : r*Real.log r/z ≤ Real.exp ((6/1000:ℝ)*Real.log r) := by
    calc
      _ = (r/z)*Real.log r := by ring
      _ ≤ Real.exp (b*Real.log r)*Real.exp ((1/200:ℝ)*Real.log r) :=
        mul_le_mul hratio (by simpa only [pow_one] using hpoly)
          (zero_le_one.trans hL) (Real.exp_pos _).le
      _ = Real.exp ((b+1/200)*Real.log r) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_right hb (zero_le_one.trans hL)
        nlinarith only [hh,hL])
  exact (mul_le_mul_of_nonneg_left hstar hC).trans hconstant
end BinaryAdjacencyRank
