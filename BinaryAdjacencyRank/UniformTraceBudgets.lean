module

public import BinaryAdjacencyRank.UniformCubicSquare
public import BinaryAdjacencyRank.TraceParameterBudget

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The binary cardinality of an n-dimensional trace space is at most e^n. -/
theorem two_pow_le_exp_nat (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have hh : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hh n
  simpa only [← Real.exp_nat_mul, mul_one] using hp

/-- The trace mass error itself is bounded by exp(-θ/2), in addition to
the conditional quotient error in the earlier absorption lemma. -/
theorem trace_mass_error_absorption (θ d e : ℝ) (hθ : 16 ≤ θ) (hd₀ : 0 ≤ d)
    (hd : d ≤ Real.exp (θ / 4)) (he₀ : 0 ≤ e) (he : e ≤ Real.exp (-θ)) :
    d * (Real.exp (-θ) + e) ≤ Real.exp (-θ / 2) := by
  let ε := d * (Real.exp (-θ) + e)
  obtain ⟨hε₀, hhalf, hratio⟩ := trace_small_error_absorption θ d e hθ hd₀ hd he₀ he
  have hden : 0 < 1 - ε := by linarith only [hhalf]
  have hh : ε ≤ ε / (1 - ε) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith only [sq_nonneg ε]
  exact hh.trans hratio

/-- Explicit finite inequalities making both the mass error and the bank
sampling error small relative to the varying spectral-gap parameter. -/
theorem trace_budgets_of_finite_bounds (c₀ F z θ : ℝ) (n : ℕ) (hc₀ : 0 < c₀)
    (hF : 1 ≤ F) (hFz : F ≤ z) (hz : 0 < z) (hzC : 16 / c₀ ≤ z)
    (hθ : 16 ≤ θ) (hθlog : 4 * Real.log z ≤ θ) (hθz : θ ≤ z / 100)
    (hn : (n : ℝ) ≤ θ / 4) :
    Real.exp (-z / 10) ≤ Real.exp (-θ) ∧ (2 : ℝ) ^ n ≤ Real.exp (θ / 4) ∧
      (2 : ℝ) ^ n * (Real.exp (-θ) + Real.exp (-z / 10)) ≤ (c₀ / F) / 16 ∧
      Real.exp (-z / 10) ≤ (c₀ / F) / 2 := by
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hlam : 0 < c₀ / F := div_pos hc₀ hFpos
  have he : Real.exp (-z / 10) ≤ Real.exp (-θ) := Real.exp_le_exp.mpr (by linarith only [hθz, hz])
  have hd : (2 : ℝ) ^ n ≤ Real.exp (θ / 4) :=
    (two_pow_le_exp_nat n).trans (Real.exp_le_exp.mpr hn)
  have herr := trace_mass_error_absorption θ ((2 : ℝ) ^ n) (Real.exp (-z / 10)) hθ
    (by positivity) hd (Real.exp_pos _).le he
  have hexpsq : Real.exp (2 * Real.log z) = z ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hz]
    ring
  have hdecay : Real.exp (-θ / 2) ≤ 1 / z ^ 2 := by
    have hh := Real.exp_le_exp.mpr (by linarith only [hθlog] : -θ / 2 ≤ -(2 * Real.log z))
    rw [Real.exp_neg, hexpsq, ← one_div] at hh
    exact hh
  have hcz : 16 ≤ c₀ * z := by
    have hh := (div_le_iff₀ hc₀).mp hzC
    nlinarith only [hh]
  have hquot : 1 / z ^ 2 ≤ (c₀ / z) / 16 := by
    rw [div_div]
    apply (div_le_div_iff₀ (pow_pos hz 2) (by positivity : 0 < z * 16)).mpr
    have hh := mul_le_mul_of_nonneg_right hcz hz.le
    nlinarith only [hh]
  have hgap : (c₀ / z) / 16 ≤ (c₀ / F) / 16 :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hc₀.le hFpos hFz) (by norm_num)
  have herror := herr.trans (hdecay.trans (hquot.trans hgap))
  refine ⟨he, hd, herror, ?_⟩
  have hcard : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hcard
    (add_nonneg (Real.exp_pos (-θ)).le (Real.exp_pos (-z / 10)).le)
  nlinarith only [hh, herror, (Real.exp_pos (-θ)).le, hlam.le]

/-- One threshold, before the rank factor and trace dimension, satisfies
all finite trace-cell error budgets for traces of dimension at most z^(9/10). -/
theorem eventually_uniform_trace_budgets (c₀ C₁ : ℝ) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1 / 10) (hC₁ : 16 ≤ C₁) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z →
      ∀ n : ℕ, (n : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log z) →
      let θ := (c₀ / F) * z * Real.exp (-C₁ * F ^ 2)
      16 ≤ θ ∧ 0 < c₀ / F ∧ c₀ / F ≤ 1 ∧
        Real.exp (-z / 10) ≤ Real.exp (-θ) ∧
        (2 : ℝ) ^ n ≤ Real.exp (θ / 4) ∧
        (2 : ℝ) ^ n * (Real.exp (-θ) + Real.exp (-z / 10)) ≤ (c₀ / F) / 16 ∧
        Real.exp (-z / 10) ≤ (c₀ / F) / 2 := by
  have hpoly := Real.tendsto_log_atTop.eventually
    (eventually_power_le_exp 2 (19 / 20) (by norm_num))
  have hlog := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 4 (20 * Real.log 4)))
  filter_upwards [eventually_uniform_theta_bounds c₀ C₁ hc₀ hc₀₁ hC₁,
    hpoly, hlog, eventually_ge_atTop (max 2 (16 / c₀))] with z htheta hpoly hlog hz
  intro F hF hcubic n hn
  dsimp only
  let θ := (c₀ / F) * z * Real.exp (-C₁ * F ^ 2)
  obtain ⟨hlower, hupper⟩ := htheta F hF hcubic
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    ((le_max_left _ _).trans hz)
  have hzC : 16 / c₀ ≤ z := (le_max_right _ _).trans hz
  have hlog4 : 4 ≤ Real.log z := (le_max_left _ _).trans hlog
  have hlog20 : 20 * Real.log 4 ≤ Real.log z := (le_max_right _ _).trans hlog
  have hθlog : 4 * Real.log z ≤ θ := by
    have hsq : 4 * Real.log z ≤ Real.log z ^ 2 := by nlinarith only [hlog4]
    exact hsq.trans (hpoly.trans hlower)
  have hθ : 16 ≤ θ := by linarith only [hθlog, hlog4]
  have hexp4 : (4 : ℝ) ≤ Real.exp ((1 / 20 : ℝ) * Real.log z) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    apply Real.exp_le_exp.mpr
    linarith only [hlog20]
  have hscale : 4 * Real.exp ((9 / 10 : ℝ) * Real.log z) ≤
      Real.exp ((19 / 20 : ℝ) * Real.log z) := by
    calc
      _ ≤ Real.exp ((1 / 20 : ℝ) * Real.log z) *
        Real.exp ((9 / 10 : ℝ) * Real.log z) :=
          mul_le_mul_of_nonneg_right hexp4 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hnθ : (n : ℝ) ≤ θ / 4 := by
    have hh := (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 4)).trans
      (hscale.trans hlower)
    linarith only [hh]
  have hFcube : F ≤ F ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hF (show 1 ≤ 3 by decide)
  have hFz : F ≤ z := (hFcube.trans hcubic).trans (by linarith only [Real.log_le_sub_one_of_pos hzpos])
  have hlam : 0 < c₀ / F := div_pos hc₀ (zero_lt_one.trans_le hF)
  have hlam1 : c₀ / F ≤ 1 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hF)).mpr
    linarith only [hc₀₁, hF]
  exact ⟨hθ, hlam, hlam1,
    trace_budgets_of_finite_bounds c₀ F z θ n hc₀ hF hFz hzpos hzC hθ hθlog hupper hnθ⟩

end BinaryAdjacencyRank
