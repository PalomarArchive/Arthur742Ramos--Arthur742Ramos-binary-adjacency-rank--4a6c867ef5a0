module
public import BinaryAdjacencyRank.ReplacementErrorBudget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual shared-center and exposed-marginal covariance errors fit
the inverse-sixth-power variance budget uniformly at the source scales. -/
theorem source_reference_covariance_budget (r δ η ρ : ℝ)
    (hr : 0 < r) (hL : 2 ≤ Real.log r)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (hδupper : δ ≤ Real.exp (-20*Real.log r))
    (hηupper : η ≤ Real.exp (-20*Real.log r))
    (hρupper : ρ ≤ 4*Real.exp (-20*Real.log r)) :
    0 ≤ 4*(δ+η)+3*ρ ∧ 4*(δ+η)+3*ρ ≤ 1/r^6 := by
  have hbound : 4*(δ+η)+3*ρ ≤ 20*Real.exp (-20*Real.log r) := by
    linarith only [hδupper,hηupper,hρupper]
  have habs := scalar_exponential_decay_absorption 20 20 6 (Real.log r) (by linarith only [hL])
  have heq : Real.exp (-6*Real.log r)=1/r^6 := by
    have hexp := Real.exp_nat_mul (Real.log r) 6
    norm_num at hexp
    rw [show -6*Real.log r=-(6*Real.log r) by ring,Real.exp_neg,hexp,Real.exp_log hr]
    simp only [one_div]
  refine ⟨by positivity,?_⟩
  exact hbound.trans (habs.trans_eq heq)
end BinaryAdjacencyRank
