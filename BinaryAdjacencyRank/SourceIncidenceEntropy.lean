module
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The doubled incidence-character count has the exponential budget
needed by the simultaneous one/pair Fourier atom estimates. -/
theorem source_incidence_character_entropy_budget (ell m d θ q : ℝ)
    (hell : 4 ≤ ell) (hm : 0 ≤ m) (hd : 0 ≤ d) (hθ : 0 ≤ θ)
    (hmθ : m ≤ θ/64) (hdθ : d ≤ θ*ell/64) (hq : ell/2 ≤ q) :
    (2*m*(ell-1)+d)*Real.log 2 ≤ θ*q/2-θ/4 := by
  have hlog₂ : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [hh]
  have hell' : 0 ≤ ell-1 := by linarith only [hell]
  have harg : 0 ≤ 2*m*(ell-1)+d := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hlog₂ harg
  have h₂ := mul_le_mul_of_nonneg_right hmθ (show 0 ≤ ell-1 by linarith only [hell])
  have h₃ := mul_le_mul_of_nonneg_left hq hθ
  have h₄ := mul_le_mul_of_nonneg_left hell hθ
  nlinarith only [h₁,h₂,h₃,h₄,hdθ,hθ]

/-- The source group and packet bounds imply the small first-order
term ell*2^(2m) in both physical Fourier atom budgets. -/
theorem source_incidence_row_entropy_budget (ell m θ : ℝ)
    (hell : 0 < ell) (hm : 0 ≤ m) (hθ : 0 ≤ θ)
    (hmθ : m ≤ θ/64) (hlogell : Real.log ell ≤ θ/32) :
    ell*Real.exp ((2*m)*Real.log 2) ≤ Real.exp (θ/16) := by
  have hlog₂ : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [hh]
  have hm := mul_le_mul_of_nonneg_left hlog₂ (show 0 ≤ 2*m by positivity)
  calc
    _ = Real.exp (Real.log ell+(2*m)*Real.log 2) := by rw [Real.exp_add,Real.exp_log hell]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hm,hmθ,hlogell])
end BinaryAdjacencyRank
