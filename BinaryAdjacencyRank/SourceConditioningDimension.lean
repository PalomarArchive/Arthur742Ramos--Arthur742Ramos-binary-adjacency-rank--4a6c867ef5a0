module
public import BinaryAdjacencyRank.SourceUniformConditioningCost
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- All protected traces in the source construction remain within the
uniform trace lemma's dimension range, including terminal registrations. -/
theorem eventually_source_conditioning_dimension (b : ℝ) (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ q z : ℝ,
      q ≤ Real.exp ((85/100:ℝ)*Real.log r) →
      Real.exp ((1-b)*Real.log r) ≤ z →
      Real.exp ((99/100:ℝ)*Real.log r) ≤ z →
      q+136*(r*Real.log r/z) ≤ Real.exp ((9/10:ℝ)*Real.log z) := by
  filter_upwards [eventually_source_record_scale_bound b hb,
    eventually_constant_power_margin 137 (85/100) (89/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0:ℝ))] with r hstar hconstant hL
  intro q z hq hz hzpower
  have hzpos : 0 < z := (Real.exp_pos _).trans_le hzpower
  have hs : r*Real.log r/z ≤ Real.exp ((85/100:ℝ)*Real.log r) :=
    (hstar z hz).trans (Real.exp_le_exp.mpr (by nlinarith only [hL]))
  have hlog : (99/100:ℝ)*Real.log r ≤ Real.log z := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hzpower
  calc
    _ ≤ 137*Real.exp ((85/100:ℝ)*Real.log r) := by linarith only [hq,hs]
    _ ≤ Real.exp ((89/100:ℝ)*Real.log r) := hconstant
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hlog,hL])
end BinaryAdjacencyRank
