module
public import BinaryAdjacencyRank.UniformContradictionScales
public import BinaryAdjacencyRank.PowerScaleComparison
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- All three scales controlling polynomial failure probabilities are
uniformly large before any source positions are chosen. -/
theorem eventually_source_spectral_lower_scales (c C b : ℝ)
    (hc : 0 < c) (hc₁ : c ≤ 1/10) (hC : 16 ≤ C) (hb : 0 ≤ b) (hb₁ : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ z F : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      Real.exp ((1-b)*Real.log r) ≤ z →
      Real.exp ((99/100 : ℝ)*Real.log r) ≤ z ∧
      Real.exp ((94/100 : ℝ)*Real.log r) ≤ (c/F)*z*Real.exp (-C*F^2) ∧
      Real.exp ((98/100 : ℝ)*Real.log r) ≤ (c/F)*r := by
  filter_upwards [eventually_contradiction_theta_lower c C b hc hc₁ hC hb,
    eventually_constant_power_margin (1/c) (98/100) (99/100) (by norm_num),
    eventually_log_power_margin 1 (1/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r hθ hcub hpoly hL hr
  intro z F hF hcube hz
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have hsmall := mul_le_mul_of_nonneg_right hb₁ hL₀
  have hz' : Real.exp ((99/100 : ℝ)*Real.log r) ≤ z :=
    (Real.exp_le_exp.mpr (by nlinarith only [hsmall,hL])).trans hz
  have hθ' : Real.exp ((94/100 : ℝ)*Real.log r) ≤ (c/F)*z*Real.exp (-C*F^2) :=
    (Real.exp_le_exp.mpr (by nlinarith only [hsmall,hL])).trans (hθ z F hF hcube hz)
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hFlog : F ≤ Real.log r := by
    have hh : F ≤ F^3 := by simpa only [pow_one] using pow_le_pow_right₀ hF (show 1 ≤ 3 by decide)
    exact hh.trans hcube
  have hFpow : F ≤ Real.exp ((1/100 : ℝ)*Real.log r) := hFlog.trans (by simpa only [pow_one] using hpoly)
  have hdiv : Real.exp ((99/100 : ℝ)*Real.log r) ≤ r/F := by
    calc
      _ = r/Real.exp ((1/100 : ℝ)*Real.log r) := by
        conv_rhs => enter [1]; rw [← Real.exp_log hr]
        rw [← Real.exp_sub]; congr 1; ring
      _ ≤ _ := div_le_div_of_nonneg_left hr.le hFpos hFpow
  have hcub' := mul_le_mul_of_nonneg_left hcub hc.le
  have hleft : c*((1/c)*Real.exp ((98/100 : ℝ)*Real.log r)) = Real.exp ((98/100 : ℝ)*Real.log r) := by field_simp
  rw [hleft] at hcub'
  refine ⟨hz',hθ',hcub'.trans ?_⟩
  convert mul_le_mul_of_nonneg_left hdiv hc.le using 1 <;> ring

/-- The adjacency-rank term in (3.1) is small relative to theta times
the group size, uniformly in the source cubic rank regime. -/
theorem eventually_source_dimension_product_budget (c C ε : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ F z ell d : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < z →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ ell → d ≤ z*F →
      d ≤ ε*((c/F)*z*Real.exp (-C*F^2))*ell := by
  filter_upwards [eventually_uniform_cubic_square C (1/100) hC (by norm_num),
    eventually_log_power_margin 1 (1/100) (by norm_num),
    eventually_constant_power_margin (1/(ε*c)) (2/100) (97/100) (by norm_num)]
    with r hquad hpoly hmargin
  intro F z ell d hF hcube hz hell hd
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hF₂ : F^2 ≤ Real.log r := by
    have hh := mul_le_mul_of_nonneg_right hF (sq_nonneg F)
    nlinarith only [hh,hcube]
  have hFpow : F^2 ≤ Real.exp ((1/100 : ℝ)*Real.log r) := hF₂.trans (by simpa only [pow_one] using hpoly)
  have hE : Real.exp (C*F^2) ≤ Real.exp ((1/100 : ℝ)*Real.log r) :=
    Real.exp_le_exp.mpr (hquad F hF hcube)
  have hnum : F^2*Real.exp (C*F^2) ≤ Real.exp ((2/100 : ℝ)*Real.log r) := by
    calc
      _ ≤ Real.exp ((1/100 : ℝ)*Real.log r)*Real.exp ((1/100 : ℝ)*Real.log r) :=
        mul_le_mul hFpow hE (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hbound : F^2*Real.exp (C*F^2) ≤ (ε*c)*ell := by
    have hh := mul_le_mul_of_nonneg_left (hmargin.trans hell) (mul_pos hε hc).le
    have he : (ε*c)*((1/(ε*c))*Real.exp ((2/100 : ℝ)*Real.log r)) = Real.exp ((2/100 : ℝ)*Real.log r) := by field_simp
    rw [he] at hh
    exact hnum.trans hh
  have hbound' := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-(C*F^2))).le
  have he : Real.exp (C*F^2)*Real.exp (-(C*F^2)) = 1 := by rw [← Real.exp_add]; simp
  have hmain : F^2 ≤ ε*c*ell*Real.exp (-C*F^2) := by
    simpa only [mul_assoc,he,mul_one,neg_mul] using hbound'
  have hh := mul_le_mul_of_nonneg_left hmain hz.le
  apply hd.trans
  calc
    _ ≤ (ε*c*z*Real.exp (-C*F^2)*ell)/F := (le_div_iff₀ hFpos).mpr (by
      convert hh using 1 <;> ring)
    _ = _ := by ring
end BinaryAdjacencyRank
