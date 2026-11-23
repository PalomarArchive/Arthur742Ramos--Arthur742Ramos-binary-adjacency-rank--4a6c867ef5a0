module
public import BinaryAdjacencyRank.PowerScaleComparison
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The sublinear role bound fits the pre-existing trace-cell dimension
regime under the source contradiction lower bound for z. -/
theorem source_trace_dimension_from_role_count (r z n b : ℝ)
    (hr : 1 ≤ r) (hb : b ≤ 1/10000)
    (hz : Real.exp ((1-b)*Real.log r) ≤ z)
    (hn : n ≤ Real.exp ((85/100 : ℝ)*Real.log r)) :
    n ≤ Real.exp ((9/10 : ℝ)*Real.log z) := by
  have hzpos : 0 < z := (Real.exp_pos _).trans_le hz
  have hzlog := Real.log_le_log (Real.exp_pos _) hz
  rw [Real.log_exp] at hzlog
  have hL := Real.log_nonneg hr
  have hh := mul_le_mul_of_nonneg_right hb hL
  apply hn.trans (Real.exp_le_exp.mpr ?_)
  nlinarith only [hh,hzlog,hL]

/-- The calibration smallness assumptions hold before the number of
fixed vertices and the even target degree are chosen. -/
theorem eventually_source_calibration_budgets :
    ∀ᶠ r : ℝ in atTop, ∀ t s b h : ℝ,
      t ≤ Real.exp ((55/100 : ℝ)*Real.log r) →
      s ≤ Real.exp ((84/100 : ℝ)*Real.log r) →
      b ≤ Real.exp ((57/100 : ℝ)*Real.log r) → r ≤ h →
      16 ≤ h ∧ t ≤ h/4 ∧ s+b ≤ h/1000 := by
  filter_upwards [eventually_constant_power_margin 4 (55/100) 1 (by norm_num),
    eventually_constant_power_margin 2000 (84/100) 1 (by norm_num),
    eventually_ge_atTop (16:ℝ)] with r htbud hsbud hr
  intro t s b h ht hs hb hh
  have hrpos : 0 < r := by linarith only [hr]
  rw [one_mul,Real.exp_log hrpos] at htbud hsbud
  have hL : 0 ≤ Real.log r := Real.log_nonneg (by linarith only [hr])
  have hb' : b ≤ Real.exp ((84/100 : ℝ)*Real.log r) :=
    hb.trans (Real.exp_le_exp.mpr (by nlinarith only [hL]))
  exact ⟨hr.trans hh,by linarith only [ht,htbud,hh],by linarith only [hs,hb',hsbud,hh]⟩

/-- The source ceiling budget meets both lower requirements of the
uniform integer transfer-capacity theorem. -/
theorem eventually_source_transfer_capacity_budget :
    ∀ᶠ r : ℝ in atTop, ∀ t M : ℝ,
      0 ≤ t → t ≤ Real.exp ((55/100 : ℝ)*Real.log r) →
      t*(Real.log r)^2 ≤ M →
      t ≤ M ∧ t*Real.sqrt (Real.log (4*t+4)) ≤ M := by
  filter_upwards [eventually_constant_power_margin 8 (55/100) (60/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with r h8 hL
  intro t M ht₀ ht hM
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have hE : (1:ℝ) ≤ Real.exp ((55/100 : ℝ)*Real.log r) := Real.one_le_exp_iff.mpr (by positivity)
  have hbound : 4*t+4 ≤ Real.exp ((Real.log r)^2) := by
    calc
      _ ≤ 8*Real.exp ((55/100 : ℝ)*Real.log r) := by linarith only [ht,hE]
      _ ≤ Real.exp ((60/100 : ℝ)*Real.log r) := h8
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hL])
  have hlog := Real.log_le_log (by linarith only [ht₀] : 0 < 4*t+4) hbound
  rw [Real.log_exp] at hlog
  have hroot : Real.sqrt (Real.log (4*t+4)) ≤ Real.log r :=
    (Real.sqrt_le_left hL₀).mpr hlog
  have hL₂ : 1 ≤ (Real.log r)^2 := one_le_pow₀ hL
  have hLL₂ : Real.log r ≤ (Real.log r)^2 := by nlinarith only [hL]
  refine ⟨?_,?_⟩
  · exact (by nlinarith only [mul_le_mul_of_nonneg_left hL₂ ht₀] : t ≤ t*(Real.log r)^2).trans hM
  · exact (mul_le_mul_of_nonneg_left (hroot.trans hLL₂) ht₀).trans hM
end BinaryAdjacencyRank
