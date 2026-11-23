module

public import BinaryAdjacencyRank.UniformSpectrumDimension

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Positive loss budgets scale from z/F to the spectrum exponent. -/
theorem spectrum_budget_scale (H lam κ z : ℝ) (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1)
    (hκ : 0 ≤ κ) (hz : 0 ≤ z) (hH : H ≤ κ * lam * z / 2) :
    H * (1 + Real.log 2 / lam) ≤ κ * z := by
  have hlog₀ : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
  have hlog₁ : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hh]
  have hm := mul_le_mul_of_nonneg_right hH
    (show 0 ≤ 1 + Real.log 2 / lam by positivity)
  have hform : (κ * lam * z / 2) * (1 + Real.log 2 / lam) =
      (κ * z / 2) * (lam + Real.log 2) := by
    field_simp
  rw [hform] at hm
  have hcap : (κ * z / 2) * (lam + Real.log 2) ≤ κ * z := by
    have hcoef : 0 ≤ κ * z / 2 := by positivity
    have hh := mul_le_mul_of_nonneg_left
      (show lam + Real.log 2 ≤ 2 by linarith only [hlam₁, hlog₁]) hcoef
    nlinarith only [hh]
  exact hm.trans hcap

/-- Uniform choice of the growth and threshold constants for the small
spectrum bound. The eventual threshold is chosen before F and n; all F in the
cubic regime and all dimensions n≤zF are covered at once. -/
theorem exists_uniform_spectrum_budget (c₀ κ : ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧
      ∀ᶠ z : ℝ in atTop, ∀ (F : ℝ) (n : ℕ), 1 ≤ F → F ^ 3 ≤ Real.log z →
        (n : ℝ) ≤ z * F →
        (let lam := c₀ / F
         let θ := lam * z * Real.exp (-C₁ * F ^ 2)
         let K := Real.exp (c₁ * lam * z)
         dualityLogLoss (Real.exp (-θ)) n K (dualityStage n K) *
           (1 + Real.log 2 / lam) ≤ κ * z) := by
  let c₁ := κ / 6400
  let A := Real.log 2 / (c₁ * c₀)
  let C := 3 * Real.log 2 + Real.log 2 ^ 2 / (c₁ * c₀)
  let s := Real.log (6400 / κ)
  let C₁ := C + s
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := div_nonneg hlog2.le (mul_pos hc₁ hc₀).le
  have hC : 0 < C := by dsimp [C]; positivity
  have hs : 0 ≤ s := Real.log_nonneg ((le_div_iff₀ hκ).mpr (by linarith))
  have hC₁ : 0 < C₁ := add_pos_of_pos_of_nonneg hC hs
  have hexps : Real.exp (-s) = κ / 6400 := by
    dsimp [s]
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hκ)]
    field_simp
  have hdimerror := eventually_uniform_dimension_error_lt A (κ * c₀ / 6400) hA (by positivity)
  have hgeoerror := eventually_uniform_geometric_error_lt C (κ * c₀ / (6400 * Real.log 4)) hC
    (by positivity)
  refine ⟨c₁, C₁, hc₁, hC₁, ?_⟩
  filter_upwards [hdimerror, hgeoerror, eventually_gt_atTop (0 : ℝ)] with z hde hge hz
  intro F n hF hcubic hdim
  let lam := c₀ / F
  let θ := lam * z * Real.exp (-C₁ * F ^ 2)
  let K := Real.exp (c₁ * lam * z)
  let t := dualityStage n K
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hlam : 0 < lam := div_pos hc₀ hFpos
  have hlam₁ : lam ≤ 1 := (div_le_one hFpos).mpr (hc₀₁.trans hF)
  have ht : (t : ℝ) < 3 + A * F ^ 2 := by
    have hh := dualityStage_exp_scale_lt n z F c₀ c₁ hz hFpos hc₀ hc₁ hdim
    convert hh using 1 <;> dsimp [A] <;> ring
  have hstage : (t : ℝ) * Real.log 2 ≤ C * F ^ 2 :=
    dualityStage_log_two_le n z F c₀ c₁ hz hF hc₀ hc₁ hdim
  have hT : (2 : ℝ) ^ t ≤ Real.exp (C * F ^ 2) := by
    calc
      _ = Real.exp ((t : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := Real.exp_le_exp.mpr hstage
  have hconvert (D : ℝ) (he : D * F / z < κ * c₀ / 6400) :
      D ≤ κ * lam * z / 6400 := by
    have hh := (div_lt_iff₀ hz).mp he
    have hh' : D ≤ ((κ * c₀ / 6400) * z) / F := (le_div_iff₀ hFpos).mpr hh.le
    convert hh' using 1 <;> dsimp [lam] <;> ring
  have hD : ((t : ℝ) + 1) * Real.log (n + 2) ≤ κ * lam * z / 6400 :=
    hconvert _ (hde F n t hF hcubic hdim ht)
  have hG : (2 : ℝ) ^ t * Real.log 4 ≤ κ * lam * z / 6400 := by
    apply hconvert
    have hm := mul_le_mul_of_nonneg_right hT hFpos.le
    have hd := div_le_div_of_nonneg_right hm hz.le
    calc
      _ = Real.log 4 * ((2 : ℝ) ^ t * F / z) := by ring
      _ ≤ Real.log 4 * (Real.exp (C * F ^ 2) * F / z) :=
        mul_le_mul_of_nonneg_left hd hlog4.le
      _ < Real.log 4 * (κ * c₀ / (6400 * Real.log 4)) :=
        mul_lt_mul_of_pos_left (hge F hF hcubic) hlog4
      _ = _ := by field_simp
  have hθ : (2 : ℝ) ^ t * θ ≤ κ * lam * z / 6400 := by
    have hh := geometric_threshold_absorption t F C C₁ s (lam * z) hF hs (by positivity)
      hstage (by rfl)
    rw [hexps] at hh
    change (2 : ℝ) ^ t * θ ≤ _ at hh
    convert hh using 1 <;> ring
  have hKterm : c₁ * lam * z ≤ κ * lam * z / 6400 := by
    have hh : c₁ * lam * z = κ * lam * z / 6400 := by dsimp [c₁]; ring
    exact hh.le
  have hH : dualityLogLoss (Real.exp (-θ)) n K t ≤ κ * lam * z / 2 := by
    change dualityLogLoss (Real.exp (-θ)) n (Real.exp (c₁ * lam * z)) t ≤ _
    rw [dualityLogLoss_exp]
    have hpos : 0 ≤ κ * lam * z := by positivity
    nlinarith only [hD, hG, hθ, hKterm, hpos]
  exact spectrum_budget_scale _ lam κ z hlam hlam₁ hκ.le hz.le hH

end BinaryAdjacencyRank
