module
public import BinaryAdjacencyRank.UniformSourceConstructionBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The source rounded-position power bounds supply every finite input
of the uniform completed reserve constructor after one scalar threshold. -/
theorem eventually_source_completed_reserve_inputs (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ r : ℝ in atTop, ∀ t h M : ℕ,
      Real.exp ((49/100:ℝ)*Real.log r) ≤ (t:ℝ) →
      (t:ℝ) ≤ Real.exp ((55/100:ℝ)*Real.log r) →
      (M:ℝ) ≤ Real.exp ((56/100:ℝ)*Real.log r) →
      r ≤ h → (t:ℝ)*(Real.log r)^2 ≤ M →
      512 ≤ t ∧ 16 ≤ h ∧ (t:ℝ) ≤ (h:ℝ)/4 ∧ 4*t ≤ M ∧
      (t:ℝ)*Real.sqrt (Real.log (4*(t:ℝ)+4)) ≤ M ∧
      B*(M:ℝ)*Real.sqrt (t:ℝ)+32*(M:ℝ)+2*t ≤ (h:ℝ)/1000 := by
  filter_upwards [eventually_source_calibration_budgets,eventually_source_transfer_capacity_budget,
    eventually_constant_power_margin B (167/200) (84/100) (by norm_num),
    eventually_constant_power_margin 34 (56/100) (57/100) (by norm_num),
    eventually_constant_power_margin 512 0 (49/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ))]
    with r hcal htransfer hBpow h34 h512 hL
  intro t h M htlo ht hM hh hMlo
  have hL₀ : 0 ≤ Real.log r := by linarith only [hL]
  have hmono : Real.exp ((55/100:ℝ)*Real.log r) ≤ Real.exp ((56/100:ℝ)*Real.log r) :=
    Real.exp_le_exp.mpr (by nlinarith only [hL₀])
  have hsqrt : Real.sqrt (t:ℝ) ≤ Real.exp ((55/200:ℝ)*Real.log r) := by
    apply (Real.sqrt_le_left (Real.exp_pos _).le).mpr
    rw [← Real.exp_nat_mul]
    convert ht using 1 <;> congr 1 <;> ring
  have hproduct := mul_le_mul hM hsqrt (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hS : B*(M:ℝ)*Real.sqrt (t:ℝ) ≤ Real.exp ((84/100:ℝ)*Real.log r) := by
    apply le_trans ?_ hBpow
    have hp : (M:ℝ)*Real.sqrt (t:ℝ) ≤ Real.exp ((167/200:ℝ)*Real.log r) := by
      rw [← Real.exp_add] at hproduct
      convert hproduct using 1 <;> congr 1 <;> ring
    nlinarith only [mul_le_mul_of_nonneg_left hp hB]
  have hpanel : 32*(M:ℝ)+2*t ≤ Real.exp ((57/100:ℝ)*Real.log r) := by
    have ht' := ht.trans hmono
    have hh' : 32*(M:ℝ)+2*t ≤ 34*Real.exp ((56/100:ℝ)*Real.log r) := by
      linarith only [hM,ht']
    exact hh'.trans h34
  obtain ⟨hh16,hth,hsmall⟩ := hcal (t:ℝ) (B*(M:ℝ)*Real.sqrt (t:ℝ)) (32*(M:ℝ)+2*t) h ht hS hpanel hh
  have ht512 : 512 ≤ t := by
    have h512' : (512:ℝ) ≤ (t:ℝ) := by
      have hh' : (512:ℝ) ≤ Real.exp ((49/100:ℝ)*Real.log r) := by
        simpa only [zero_mul,Real.exp_zero,mul_one] using h512
      exact hh'.trans htlo
    exact_mod_cast h512'
  have hfour : 4*t ≤ M := by
    have hL4 : (4:ℝ) ≤ (Real.log r)^2 := by nlinarith only [hL]
    have hh' := mul_le_mul_of_nonneg_left hL4 (Nat.cast_nonneg t : (0:ℝ) ≤ t)
    have hh'' : 4*(t:ℝ) ≤ M := by nlinarith only [hh',hMlo]
    exact_mod_cast hh''
  refine ⟨ht512,by exact_mod_cast hh16,hth,hfour,?_,?_⟩
  · exact (htransfer t M (Nat.cast_nonneg _) ht hMlo).2
  · convert hsmall using 1 <;> ring
end BinaryAdjacencyRank
