module
public import BinaryAdjacencyRank.ContradictionParameterScales
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The root cutoff can be transferred to the regular-order logarithm,
retaining its small absolute cubic constant. -/
theorem contradiction_cubic_scale_transfer (r z F c A : ℝ)
    (hr : 1 ≤ r) (hz : 1 ≤ z) (hA : 0 < A) (hrA : A ≤ r)
    (hc : 0 ≤ c) (hcubic : F^3 ≤ c^3*Real.log z) (hramsey : z ≤ A*r) :
    Real.log z ≤ 2*Real.log r ∧ F^3 ≤ 2*c^3*Real.log r := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hh := Real.log_le_log (zero_lt_one.trans_le hz) hramsey
  rw [Real.log_mul hA.ne' hrpos.ne'] at hh
  have hAlog := Real.log_le_log hA hrA
  have hlog : Real.log z ≤ 2*Real.log r := by linarith only [hh,hAlog]
  refine ⟨hlog,hcubic.trans ?_⟩
  have hm := mul_le_mul_of_nonneg_left hlog (pow_nonneg hc 3)
  nlinarith only [hm]

/-- Under the contradiction hypothesis the spectrum threshold remains
almost linear in regular order, uniformly over the cubic rank regime. -/
theorem eventually_contradiction_theta_lower (c₀ C₁ b : ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁) (hb : 0 ≤ b) :
    ∀ᶠ r : ℝ in atTop, ∀ z F : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      Real.exp ((1-b)*Real.log r) ≤ z →
      Real.exp (((19/20 : ℝ)-b)*Real.log r) ≤
        (c₀/F)*z*Real.exp (-C₁*F^2) := by
  filter_upwards [eventually_uniform_theta_bounds c₀ C₁ hc₀ hc₀₁ hC₁,
    eventually_ge_atTop (1 : ℝ)] with r hθ hr
  intro z F hF hcubic hz
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hratio : r*Real.exp (-b*Real.log r) ≤ z := by
    calc
      _ = Real.exp (Real.log r)*Real.exp (-b*Real.log r) := by rw [Real.exp_log hrpos]
      _ = Real.exp ((1-b)*Real.log r) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ z := hz
  have hh := (hθ F hF hcubic).1
  have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-b*Real.log r)).le
  have hm' := mul_le_mul_of_nonneg_left hratio
    (mul_nonneg (div_nonneg hc₀.le (zero_lt_one.trans_le hF).le)
      (Real.exp_pos (-C₁*F^2)).le)
  calc
    _ = Real.exp ((19/20 : ℝ)*Real.log r)*Real.exp (-b*Real.log r) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ ((c₀/F)*r*Real.exp (-C₁*F^2))*Real.exp (-b*Real.log r) := hm
    _ ≤ _ := by nlinarith only [hm']

/-- The group-size numerator dominates any slightly smaller power of
regular order; the eventual threshold precedes all varying parameters. -/
theorem eventually_source_group_scale_lower (C ε b : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ F a : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      (1/10 : ℝ)*Real.exp (-b*Real.log r) ≤ a →
      Real.exp ((1-4*b-ε)*Real.log r) ≤
        a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8 := by
  have hpoly := Real.tendsto_log_atTop.eventually
    (eventually_power_le_exp 8 (ε/3) (by positivity))
  have hconst := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (3*Real.log (10000 : ℝ)/ε))
  filter_upwards [eventually_uniform_cubic_square (2*C) (ε/3) (by positivity) (by positivity),
    hpoly,hconst,eventually_gt_atTop (1 : ℝ)] with r hquad hpoly hconst hr
  intro F a hF hcubic ha
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hl : 0 < Real.log r := Real.log_pos hr
  have hq := hquad F hF hcubic
  have hac : ((1/10 : ℝ)*Real.exp (-b*Real.log r))^4 ≤ a^4 :=
    pow_le_pow_left₀ (by positivity) ha 4
  have hc : (10000 : ℝ) ≤ Real.exp ((ε/3)*Real.log r) := by
    have hh : Real.log (10000 : ℝ) ≤ (ε/3)*Real.log r := by
      have hm := mul_le_mul_of_nonneg_left hconst (show 0 ≤ ε/3 by positivity)
      field_simp at hm
      linarith only [hm]
    exact (Real.exp_log (by norm_num : (0 : ℝ) < 10000)).symm.trans_le (Real.exp_le_exp.mpr hh)
  have hexp : Real.exp (-2*C*F^2) ≥ Real.exp (-(ε/3)*Real.log r) := by
    apply Real.exp_le_exp.mpr
    linarith only [hq]
  apply (le_div_iff₀ (pow_pos hl 8)).mpr
  have hm := mul_le_mul_of_nonneg_left hpoly (Real.exp_pos ((1-4*b-ε)*Real.log r)).le
  have ha' := mul_le_mul_of_nonneg_right hac hrpos.le
  have hlower := mul_le_mul ha' hexp (Real.exp_pos _).le (mul_nonneg (pow_nonneg (le_trans (by positivity : (0:ℝ) ≤ (1/10)*Real.exp (-b*Real.log r)) ha) 4) hrpos.le)
  have hidentity : ((1/10 : ℝ)*Real.exp (-b*Real.log r))^4*r*
      Real.exp (-(ε/3)*Real.log r) =
      Real.exp (((1-4*b-ε)+ε/3)*Real.log r)*Real.exp ((ε/3)*Real.log r)/10000 := by
    rw [mul_pow,← Real.exp_nat_mul]
    calc
      _ = (1/10000 : ℝ)*(Real.exp (4*(-b*Real.log r))*Real.exp (Real.log r)*
          Real.exp (-(ε/3)*Real.log r)) := by rw [Real.exp_log hrpos]; norm_num; ring
      _ = Real.exp (4*(-b*Real.log r)+Real.log r+(-(ε/3)*Real.log r))/10000 := by
        rw [← Real.exp_add,← Real.exp_add]; ring
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

  rw [hidentity] at hlower
  have hfactor : Real.exp (((1-4*b-ε)+ε/3)*Real.log r) ≤
      Real.exp (((1-4*b-ε)+ε/3)*Real.log r)*Real.exp ((ε/3)*Real.log r)/10000 := by
    have hh := mul_le_mul_of_nonneg_left hc
      (Real.exp_pos (((1-4*b-ε)+ε/3)*Real.log r)).le
    linarith only [hh]
  have hid : Real.exp ((1-4*b-ε)*Real.log r)*Real.exp ((ε/3)*Real.log r) =
      Real.exp (((1-4*b-ε)+ε/3)*Real.log r) := by rw [← Real.exp_add]; congr 1; ring
  exact hm.trans ((le_of_eq hid).trans (hfactor.trans hlower))
end BinaryAdjacencyRank
