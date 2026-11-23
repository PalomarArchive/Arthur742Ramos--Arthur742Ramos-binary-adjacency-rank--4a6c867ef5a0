module
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The actual source Fourier and graph-order scales supply the common
inverse-power mean, exceptional-center and marginal errors. -/
theorem eventually_source_reference_error_scales :
    ∀ᶠ r : ℝ in atTop, ∀ θ z : ℝ,
      Real.exp ((94/100:ℝ)*Real.log r) ≤ θ →
      Real.exp ((99/100:ℝ)*Real.log r) ≤ z →
      2 ≤ Real.log r ∧
      Real.exp (-θ/2)/2 ≤ Real.exp (-20*Real.log r) ∧
      Real.exp (-z/4) ≤ Real.exp (-20*Real.log r) ∧
      4*Real.exp (-20*Real.log r) ≤ 1 := by
  filter_upwards [eventually_log_power_margin 1 (1/10) (by norm_num),
    eventually_constant_power_margin 80 (1/10) (94/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))] with r hlog h80 hL
  intro θ z hθ hz
  have hL₀ : 0 ≤ Real.log r := by linarith only [hL]
  have h80L : 80*Real.log r ≤ Real.exp ((94/100:ℝ)*Real.log r) :=
    (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hlog) (by norm_num)).trans h80
  have h20θ : 20*Real.log r ≤ θ/2 := by linarith only [h80L,hθ,hL₀]
  have h20z : 20*Real.log r ≤ z/4 := by
    have hh : Real.exp ((94/100:ℝ)*Real.log r) ≤ Real.exp ((99/100:ℝ)*Real.log r) :=
      Real.exp_le_exp.mpr (by nlinarith only [hL₀])
    linarith only [h80L,hh,hz]
  have hlog4 : Real.log (4:ℝ) ≤ 3 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    norm_num at hh
    exact hh
  have hehalf : Real.exp (-20*Real.log r) ≤ 1/4 := by
    calc
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith only [hL,hlog4])
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 4)]; norm_num
  refine ⟨hL,?_,Real.exp_le_exp.mpr (by linarith only [h20z]),by linarith only [hehalf]⟩
  exact (show Real.exp (-θ/2)/2 ≤ Real.exp (-θ/2) by linarith only [Real.exp_pos (-θ/2)]).trans
    (Real.exp_le_exp.mpr (by linarith only [h20θ]))
end BinaryAdjacencyRank
