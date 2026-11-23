module
public import BinaryAdjacencyRank.ReplacementErrorBudget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The source single-vertex degree error, including its approximate
mean and calibration offset, has a fixed square-root constant and an
inverse-polynomial tail for every at-most-3r exposed neighborhood. -/
theorem source_degree_tail_budget (r δ η : ℝ) (N : ℕ)
    (hr : 0 < r) (hL : 1 ≤ Real.log r) (hN : 0 < N) (hNr : (N:ℝ) ≤ 3*r)
    (hδ : 0 ≤ δ) (hδr : δ ≤ Real.exp (-20*Real.log r))
    (hη : η ≤ Real.exp (-20*Real.log r)) :
    16*Real.sqrt (r*Real.log r)+(N:ℝ)*δ ≤ 17*Real.sqrt (r*Real.log r) ∧
      2*(η+2*Real.exp (-(16*Real.sqrt (r*Real.log r))^2/(4*(N:ℝ)))) ≤
        6*Real.exp (-20*Real.log r) ∧
      17*Real.sqrt (r*Real.log r)+3 ≤ 20*Real.sqrt (r*Real.log r) := by
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hr₁ : 1 ≤ r := (Real.log_nonneg_iff hr).mp hL₀
  have hroot : 1 ≤ Real.sqrt (r*Real.log r) := by
    apply Real.one_le_sqrt.mpr
    have hh := mul_le_mul hr₁ hL (by norm_num : (0:ℝ)≤1) hr.le
    simpa only [one_mul] using hh
  have hmean : (N:ℝ)*δ ≤ 1 := by
    have hh := mul_le_mul hNr hδr hδ (show 0 ≤ 3*r by positivity)
    have hid : 3*r*Real.exp (-20*Real.log r) = 3*Real.exp (-19*Real.log r) := by
      calc
        _ = 3*Real.exp (Real.log r)*Real.exp (-20*Real.log r) :=
          congrArg (fun t => 3*t*Real.exp (-20*Real.log r)) (Real.exp_log hr).symm
        _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 1; ring
    rw [hid] at hh
    have habs := scalar_exponential_decay_absorption 3 19 0 (Real.log r) (by linarith only [hL])
    simp only [neg_zero,zero_mul,Real.exp_zero] at habs
    exact hh.trans habs
  have hexponent : -(16*Real.sqrt (r*Real.log r))^2/(4*(N:ℝ)) ≤ -20*Real.log r := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(N:ℝ))).mpr
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hr.le hL₀)]
    have hh := mul_le_mul_of_nonneg_right hNr hL₀
    nlinarith only [hh,mul_nonneg hr.le hL₀]
  have htail := Real.exp_le_exp.mpr hexponent
  refine ⟨by linarith only [hmean,hroot],?_,by linarith only [hroot]⟩
  linarith only [htail,hη]
end BinaryAdjacencyRank
