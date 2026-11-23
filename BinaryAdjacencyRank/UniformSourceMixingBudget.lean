module
public import BinaryAdjacencyRank.SourceMixingDecay
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The source dyadic mixing term divided by the rounded group size
vanishes uniformly, including the small-F density loss and Fourier cost. -/
theorem eventually_uniform_source_mixing_budget (C τ b K ε : ℝ)
    (hτ : 0 < τ) (hK : 0 < K) (hε : 0 < ε) (hb : 3*b ≤ τ/4) :
    ∀ᶠ r : ℝ in atTop, ∀ F a z ell : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → 0 < z → 0 < ell →
      a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8/2 ≤ ell →
      z ≤ K*a*r → (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ a →
      2*C*F^2 ≤ τ*Real.log r/(4*F) →
      z*F^2*Real.exp (-τ*Real.log r/F)/ell ≤ ε := by
  have hdecay := eventually_uniform_log_rank_factor_decay 8 2 (τ/2) (ε/(2000*K))
    (by positivity) (by positivity)
  filter_upwards [hdecay,Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r hdecay hL hr
  intro F a z ell hF hcubic ha hz hell hgroup hzupper halower hquad
  have hfinite := source_mixing_group_ratio a r z F (Real.log r) C τ b K ell
    ha hr hz (zero_lt_one.trans_le hF) hL hK.le hell hgroup hzupper halower hb hquad
  have hh := mul_le_mul_of_nonneg_left (hdecay F hF hcubic) (show 0 ≤ 2000*K by positivity)
  have hh' : (2000*K)*F^2*(Real.log r)^8*Real.exp (-(τ/2)*Real.log r/F) ≤ ε := by
    convert hh using 1 <;> field_simp <;> ring
  exact hfinite.trans hh'
end BinaryAdjacencyRank
