module
public import BinaryAdjacencyRank.UniformSourceControllerBudget
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The actual sliced column, exterior degree and complete source panel
pair bounds fit the controller correction budget simultaneously, after one
uniform threshold. The explicit panel-count constant is retained. -/
theorem eventually_source_actual_controller_error :
    ∀ᶠ r : ℝ in atTop, ∀ m t M width Δ ell : ℝ,
      |m-Real.sqrt r*(Real.log r)^6| ≤ 1 → m ≤ t → t*(Real.log r)^2 ≤ M →
      m/2 ≤ width → 0 < width → 0 < t → 0 ≤ M →
      0 ≤ ell → ell ≤ r → |Δ| ≤ 40*r*Real.sqrt (Real.log r) →
      18*Real.sqrt (ell*Real.log r)+20*Real.sqrt (r*Real.log r)+|Δ|/width+
        (t-1)/2+(4*Real.log r+128*M/t+1)+1 ≤ M := by
  filter_upwards [eventually_source_controller_error_budget 40 (1/128) (by norm_num) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with r hbudget hL
  intro m t M width Δ ell hm hmt hMbound hwidth hwidthpos ht hM hell hellr hΔ
  have hh := hbudget m t M width Δ hm hmt hMbound hwidth hΔ
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have hroot : Real.sqrt (ell*Real.log r) ≤ Real.sqrt (r*Real.log r) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hellr hL₀)
  have hdiv : 0 ≤ |Δ|/width := div_nonneg (abs_nonneg _) hwidthpos.le
  have hMdiv : 0 ≤ M/t := div_nonneg hM ht.le
  have hdom : 18*Real.sqrt (ell*Real.log r)+20*Real.sqrt (r*Real.log r)+|Δ|/width+
      (t-1)/2+(4*Real.log r+128*M/t+1)+1 ≤
      128*(t+Real.log r+M/t+40*Real.sqrt (r*Real.log r)+|Δ|/width+1) := by
    rw [mul_div_assoc 128 M t]
    nlinarith only [hroot,hdiv,hMdiv,ht,hL,Real.sqrt_nonneg (r*Real.log r)]
  have hsmall : 128*(t+Real.log r+M/t+40*Real.sqrt (r*Real.log r)+|Δ|/width+1) ≤ M := by
    nlinarith only [hh]
  exact hdom.trans hsmall
end BinaryAdjacencyRank
