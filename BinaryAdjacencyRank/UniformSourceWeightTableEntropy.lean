module
public import BinaryAdjacencyRank.SourceWeightTableEntropy
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The literal source group size satisfies the entropy budget for all
weight choices and frozen tables, with one threshold before the rank factor. -/
theorem eventually_source_weight_table_entropy (c C K : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ᶠ r : ℝ in atTop, ∀ F a z ell m D J : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → a ≤ 1 → 0 < z → a*r ≤ z →
      0 ≤ ell → ell ≤ a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8 →
      0 ≤ m → m ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      0 ≤ J → D ≤ K*(r*Real.log r/z+Real.log r) → J ≤ (r*Real.log r/z)*D →
      ell*Real.log (m+1)+ell*J*Real.log 2 ≤ ((c/F)*z*Real.exp (-C*F^2))/32 := by
  have hδ : 0 < 1/(32*(K+2)) := by positivity
  filter_upwards [eventually_uniform_source_logarithmic_budgets c (1/(32*(K+2))) hc hδ,
    eventually_constant_power_margin 1 (51/100) 1 (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r hbudget hmpow hL hr
  intro F a z ell m D J hF hcube ha ha₁ hz har hell₀ hell hm₀ hm hJ hD hJD
  have hFlog : F ≤ Real.log r := by
    have hh : F ≤ F^3 := by simpa only [pow_one] using pow_le_pow_right₀ hF (show 1 ≤ 3 by decide)
    exact hh.trans hcube
  have hE₁ : Real.exp (-C*F^2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have hh := mul_nonneg hC (sq_nonneg F)
    nlinarith only [hh])
  have hEsq : Real.exp (-C*F^2)^2 = Real.exp (-2*C*F^2) := by
    rw [pow_two,← Real.exp_add]; congr 1; ring
  have hell' : ell ≤ a^4*r*Real.exp (-C*F^2)^2/(Real.log r)^8 := by rw [hEsq]; exact hell
  have hratio := (hbudget a z F (Real.exp (-C*F^2)) ell ha ha₁ hz
    (zero_lt_one.trans_le hF) hFlog (Real.exp_pos _) hE₁ har hell₀ hell').2.2
  have hmr : m ≤ r := by
    have hh := hm.trans (by simpa only [one_mul] using hmpow)
    rwa [Real.exp_log hr] at hh
  have hθ : 0 < (c/F)*z*Real.exp (-C*F^2) := by positivity
  have hθid : c*z*Real.exp (-C*F^2)/F = (c/F)*z*Real.exp (-C*F^2) := by ring
  rw [hθid] at hratio
  exact source_weight_table_entropy_budget ell _ r m (r*Real.log r/z) D J K hell₀ hθ hr hL
    hm₀ hmr (by positivity) hJ hK hD hJD hratio
end BinaryAdjacencyRank
