module
public import BinaryAdjacencyRank.UniformSourceLogBudgets
public import BinaryAdjacencyRank.SourceTraceConditioningCost
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The candidate reserve and every permitted registered trace fit the
common moment budget, uniformly before the physical trace cells are chosen. -/
theorem eventually_source_uniform_conditioning_cost (b : ℝ) (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ q z F : ℝ, 0 ≤ q →
      q ≤ Real.exp ((85/100:ℝ)*Real.log r) →
      Real.exp ((1-b)*Real.log r) ≤ z →
      1 ≤ F → F^3 ≤ Real.log r →
      (200*(q+r*Real.log r/z+1))*F^2 ≤ Real.exp ((86/100:ℝ)*Real.log r) := by
  filter_upwards [eventually_source_record_scale_bound b hb,
    eventually_log_power_margin 1 (1/1000) (by norm_num),
    eventually_constant_power_margin 600 (851/1000) (86/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0:ℝ))] with r hstar hlog hconstant hL
  intro q z F hq hqbound hz hF hcube
  have hFpos : 0 ≤ F := zero_le_one.trans hF
  have hF2 : F^2 ≤ Real.log r := by
    have hh := mul_le_mul_of_nonneg_right hF (sq_nonneg F)
    nlinarith only [hh,hcube]
  have hFpower : F^2 ≤ Real.exp ((1/1000:ℝ)*Real.log r) :=
    hF2.trans (by simpa only [pow_one] using hlog)
  have hs := hstar z hz
  have hsbound : r*Real.log r/z ≤ Real.exp ((85/100:ℝ)*Real.log r) :=
    hs.trans (Real.exp_le_exp.mpr (by nlinarith only [hL]))
  have hone : (1:ℝ) ≤ Real.exp ((85/100:ℝ)*Real.log r) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hsum : 200*(q+r*Real.log r/z+1) ≤ 600*Real.exp ((85/100:ℝ)*Real.log r) := by
    linarith only [hqbound,hsbound,hone]
  calc
    _ ≤ (600*Real.exp ((85/100:ℝ)*Real.log r))*Real.exp ((1/1000:ℝ)*Real.log r) :=
      mul_le_mul hsum hFpower (sq_nonneg F) (by positivity)
    _ = 600*Real.exp ((851/1000:ℝ)*Real.log r) := by
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := hconstant
end BinaryAdjacencyRank
