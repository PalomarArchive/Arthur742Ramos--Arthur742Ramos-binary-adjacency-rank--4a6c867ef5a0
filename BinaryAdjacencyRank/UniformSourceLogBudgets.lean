module
public import BinaryAdjacencyRank.SourceGroupRatios
public import BinaryAdjacencyRank.PowerScaleComparison
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- A fixed inverse logarithmic power is uniformly below any positive
error budget after a single scalar threshold. -/
theorem eventually_inverse_power_budget (k : ℕ) (hk : 0 < k) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, C/L^k ≤ ε := by
  filter_upwards [eventually_ge_atTop (max 1 (C/ε))] with L hL
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hCL : C ≤ ε*L := by
    have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hL)
    nlinarith only [hh]
  have hp : L ≤ L^k := by
    simpa only [pow_one] using pow_le_pow_right₀ hL₁ (show 1 ≤ k by omega)
  apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hL₁) k)).mpr
  exact hCL.trans (mul_le_mul_of_nonneg_left hp hε.le)

/-- All three delicate group/entropy ratios in (3.1) are uniformly
small, keeping the exact source density and Fourier scales. -/
theorem eventually_uniform_source_logarithmic_budgets (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ a z F E ell : ℝ,
      0 < a → a ≤ 1 → 0 < z → 0 < F → F ≤ Real.log r →
      0 < E → E ≤ 1 → a*r ≤ z → 0 ≤ ell →
      ell ≤ a^4*r*E^2/(Real.log r)^8 →
      ell/(c*z*E/F) ≤ ε ∧ ell*(r*Real.log r/z)/z ≤ ε ∧
        ell*(r*Real.log r/z+Real.log r)^2/(c*z*E/F) ≤ ε := by
  have h₁ := Real.tendsto_log_atTop.eventually
    (eventually_inverse_power_budget 7 (by decide) (1/c) ε hε)
  have h₂ := Real.tendsto_log_atTop.eventually
    (eventually_inverse_power_budget 7 (by decide) 1 ε hε)
  have h₃ := Real.tendsto_log_atTop.eventually
    (eventually_inverse_power_budget 5 (by decide) (4/c) ε hε)
  filter_upwards [h₁,h₂,h₃,Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r h₁ h₂ h₃ hL hr
  intro a z F E ell ha ha₁ hz hF hFL hE hE₁ har hell₀ hell
  obtain ⟨hA,hB,hC⟩ := source_group_logarithmic_budgets a r z F E c (Real.log r)
    ha ha₁ hr hz hF hFL hE hE₁ hc hL har
  have hθ : 0 ≤ c*z*E/F := by positivity
  refine ⟨?_,?_,?_⟩
  · apply (div_le_div_of_nonneg_right hell hθ).trans (hA.trans ?_)
    convert h₁ using 1 <;> ring
  · have hh := mul_le_mul_of_nonneg_right hell (show 0 ≤ r*Real.log r/z by positivity)
    exact (div_le_div_of_nonneg_right hh hz.le).trans (hB.trans h₂)
  · have hh := mul_le_mul_of_nonneg_right hell (sq_nonneg (r*Real.log r/z+Real.log r))
    apply (div_le_div_of_nonneg_right hh hθ).trans (hC.trans ?_)
    convert h₃ using 1 <;> ring

/-- The source record scale s-star is uniformly subpolynomial under
the contradiction bound, with a quantitative bound for later role counts. -/
theorem eventually_source_record_scale_bound (b : ℝ) (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ z : ℝ,
      Real.exp ((1-b)*Real.log r) ≤ z →
      r*Real.log r/z ≤ Real.exp ((1/100 : ℝ)*Real.log r) := by
  filter_upwards [eventually_log_power_margin 1 (1/200) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r hpoly hL hr
  intro z hz
  have hzpos : 0 < z := (Real.exp_pos _).trans_le hz
  have hratio := power_scale_quotient_bound r r z 1 (1-b)
    (by rw [one_mul,Real.exp_log hr]) hz hr.le
  have he : (1-(1-b)) = b := by ring
  rw [he] at hratio
  calc
    _ = (r/z)*Real.log r := by ring
    _ ≤ Real.exp (b*Real.log r)*Real.exp ((1/200 : ℝ)*Real.log r) :=
      mul_le_mul hratio (by simpa only [pow_one] using hpoly) (by linarith only [hL]) (Real.exp_pos _).le
    _ = Real.exp ((b+1/200)*Real.log r) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ Real.log r by linarith only [hL])
      nlinarith only [hh,hL])
end BinaryAdjacencyRank
