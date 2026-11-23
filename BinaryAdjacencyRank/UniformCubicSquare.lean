module

public import BinaryAdjacencyRank.UniformSpectrumBudget
public import BinaryAdjacencyRank.UniformFourierBanks

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- A cubic rank regime makes every fixed quadratic cost o(log z),
uniformly in the varying rank factor. The split at a fixed F avoids any
unquantified use of a cube-root asymptotic. -/
theorem eventually_uniform_cubic_square (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z → C * F ^ 2 ≤ ε * Real.log z := by
  let R := max 1 (C / ε)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCR : C ≤ ε * R := by
    have hh := le_max_right 1 (C / ε)
    have h := (div_le_iff₀ hε).mp hh
    nlinarith only [h]
  filter_upwards [eventually_ge_atTop (Real.exp (C * R ^ 2 / ε))] with z hz
  intro F hF hcubic
  have hzpos : 0 < z := lt_of_lt_of_le (Real.exp_pos _) hz
  have hlog : C * R ^ 2 / ε ≤ Real.log z := by
    have hh := Real.log_le_log (Real.exp_pos _) hz
    simpa only [Real.log_exp] using hh
  by_cases hFR : R ≤ F
  · have hCF : C ≤ ε * F := hCR.trans (mul_le_mul_of_nonneg_left hFR hε.le)
    have hh := mul_le_mul_of_nonneg_right hCF (sq_nonneg F)
    have hc := mul_le_mul_of_nonneg_left hcubic hε.le
    nlinarith only [hh, hc]
  · have hFbound : F ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (zero_lt_one.trans_le hF).le (le_of_not_ge hFR) 2
    have hh := mul_le_mul_of_nonneg_left hFbound hC
    have hlog' := (div_le_iff₀ hε).mp hlog
    nlinarith only [hh, hlog']

/-- The graph spectrum scale is uniformly almost linear in z, and at
most z/100 after a fixed lower bound on its absolute constant. -/
theorem eventually_uniform_theta_bounds (c₀ C₁ : ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1 / 10)
    (hC₁ : 16 ≤ C₁) :
    ∀ᶠ z : ℝ in atTop, ∀ F : ℝ, 1 ≤ F → F ^ 3 ≤ Real.log z →
      Real.exp ((19 / 20 : ℝ) * Real.log z) ≤ (c₀ / F) * z * Real.exp (-C₁ * F ^ 2) ∧
        (c₀ / F) * z * Real.exp (-C₁ * F ^ 2) ≤ z / 100 := by
  have hCpos : 0 < C₁ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) hC₁
  have hpoly := Real.tendsto_log_atTop.eventually
    (eventually_power_le_exp 1 (1 / 100) (by norm_num))
  have hcLog := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (-100 * Real.log c₀))
  filter_upwards [eventually_uniform_cubic_square C₁ (1 / 100) hCpos.le (by norm_num),
    hpoly, hcLog, eventually_ge_atTop (2 : ℝ)] with z hquad hpoly hcLog hz
  intro F hF hcubic
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hz
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hFcube : F ≤ F ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hF (show 1 ≤ 3 by decide)
  have hFlogz : F ≤ Real.log z := hFcube.trans hcubic
  have hFexp : F ≤ Real.exp ((1 / 100 : ℝ) * Real.log z) := by
    have hp : Real.log z ≤ Real.exp ((1 / 100 : ℝ) * Real.log z) := by
      simpa only [pow_one] using hpoly
    exact hFlogz.trans hp
  have hlogF := Real.log_le_log hFpos hFexp
  rw [Real.log_exp] at hlogF
  have hc₀log : -Real.log z / 100 ≤ Real.log c₀ := by linarith only [hcLog]
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg (by linarith only [hz])
  let θ := (c₀ / F) * z * Real.exp (-C₁ * F ^ 2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hlogθ : Real.log θ = Real.log c₀ - Real.log F + Real.log z - C₁ * F ^ 2 := by
    dsimp [θ]
    simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_exp]
    ring
  have hq := hquad F hF hcubic
  refine ⟨?_, ?_⟩
  · change Real.exp ((19 / 20 : ℝ) * Real.log z) ≤ θ
    rw [← Real.exp_log hθ]
    apply Real.exp_le_exp.mpr
    rw [hlogθ]
    linarith only [hlogF, hc₀log, hq, hlogz]
  · have hlam : c₀ / F ≤ 1 / 10 := by
      have hh : c₀ ≤ c₀ * F := by nlinarith only [hF, hc₀]
      exact ((div_le_iff₀ hFpos).mpr hh).trans hc₀₁
    have hCF : 16 ≤ C₁ * F ^ 2 := by
      have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hF (n := 2)) hCpos.le
      nlinarith only [hh, hC₁]
    have hdecay : Real.exp (-C₁ * F ^ 2) ≤ 1 / 10 := by
      have hh : (10 : ℝ) ≤ Real.exp (C₁ * F ^ 2) := by
        linarith only [Real.add_one_le_exp (C₁ * F ^ 2), hCF]
      have hrecip := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) hh
      rw [show -C₁ * F ^ 2 = -(C₁ * F ^ 2) by ring, Real.exp_neg, ← one_div]
      exact hrecip
    calc
      _ ≤ ((1 / 10 : ℝ) * z) * (1 / 10) := mul_le_mul
        (mul_le_mul_of_nonneg_right hlam hzpos.le) hdecay (Real.exp_pos _).le (by positivity)
      _ = _ := by ring

end BinaryAdjacencyRank
