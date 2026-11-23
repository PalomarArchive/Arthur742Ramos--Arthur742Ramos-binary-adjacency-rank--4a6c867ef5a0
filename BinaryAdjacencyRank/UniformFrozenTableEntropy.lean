module
public import BinaryAdjacencyRank.SourceWeightTableEntropy
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The frozen set supplied by uniform code slicing meets the full
weight/table entropy budget even with the actual terminal-depth constant. -/
theorem eventually_source_frozen_table_entropy (c C A B : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ᶠ r : ℝ in atTop, ∀ F a z ell m s J : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → a ≤ 1 → 0 < z → a*r ≤ z →
      0 ≤ ell → ell ≤ a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8 →
      0 ≤ m → m ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      0 ≤ s → s ≤ B*(r*Real.log r/z) → 0 ≤ J → J ≤ A*(s+Real.log r)^2 →
      ell*Real.log (m+1)+ell*J*Real.log 2 ≤ ((c/F)*z*Real.exp (-C*F^2))/32 := by
  let K := A*(B+1)^2
  have hK : 0 ≤ K := by positivity
  have hδ : 0 < 1/(128*(K+2)) := by positivity
  filter_upwards [eventually_uniform_source_logarithmic_budgets c (1/(128*(K+2))) hc hδ,
    eventually_constant_power_margin 1 (51/100) 1 (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r hbudget hmpow hL hr
  intro F a z ell m s J hF hcube ha ha₁ hz har hell₀ hell hm₀ hm hs₀ hs hJ₀ hJ
  let S := r*Real.log r/z
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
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
  have hJ' : J ≤ K*(S+Real.log r)^2 := by
    have hsum : s+Real.log r ≤ (B+1)*(S+Real.log r) := by
      have hh := mul_nonneg hB hL₀
      dsimp [S] at *
      nlinarith only [hs,hh,hS]
    have hsq := pow_le_pow_left₀ (add_nonneg hs₀ hL₀) hsum 2
    have hh := mul_le_mul_of_nonneg_left hsq hA
    dsimp [K]
    nlinarith only [hJ,hh]
  have hbound := source_weight_table_entropy_square_bound r m (S+Real.log r)
    (K*(S+Real.log r)) J K hr hL hm₀ hmr (add_nonneg hS hL₀) hJ₀ hK
    (by nlinarith only [mul_nonneg hK hL₀]) (by nlinarith only [hJ'])
  have hsum : S+Real.log r+Real.log r ≤ 2*(S+Real.log r) := by linarith only [hS]
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ S+Real.log r+Real.log r) hsum 2
  have hbound' : Real.log (m+1)+J*Real.log 2 ≤ 4*(K+2)*(S+Real.log r)^2 := by
    have hh := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ K+2 by positivity)
    nlinarith only [hbound,hh]
  have hθid : c*z*Real.exp (-C*F^2)/F = (c/F)*z*Real.exp (-C*F^2) := by ring
  rw [hθid] at hratio
  have hratio' := (div_le_iff₀ hθ).mp hratio
  have hmul := mul_le_mul_of_nonneg_left hratio' (show 0 ≤ 4*(K+2) by positivity)
  have hid : 4*(K+2)*((1/(128*(K+2)))*((c/F)*z*Real.exp (-C*F^2))) =
      ((c/F)*z*Real.exp (-C*F^2))/32 := by field_simp <;> norm_num
  rw [hid] at hmul
  have hfinal := mul_le_mul_of_nonneg_left hbound' hell₀
  change ell*(S+Real.log r)^2 ≤ _ at hratio'
  nlinarith only [hfinal,hmul]
end BinaryAdjacencyRank
