module
public import BinaryAdjacencyRank.SourcePhysicalRoleBudget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Reserve dimension, terminal registration and the physical bank count
fit one common trace-moment cost in the source regime. The bound is
uniform over every later terminal class and additional row trace. -/
theorem source_common_trace_conditioning_cost (r z roles q s : ℝ)
    (hr : 0 < r) (hL : 1 ≤ Real.log r) (hz : 0 < z) (hzupper : z ≤ 2*r)
    (hroles : 1 ≤ roles) (hrolesupper : roles ≤ z^4) (hq : 0 ≤ q)
    (hs : s ≤ 136*(r*Real.log r/z)) :
    q+s+Real.log (4*roles) ≤ 200*(q+r*Real.log r/z+1) := by
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have hrolespos : 0 < roles := zero_lt_one.trans_le hroles
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh
    exact hh
  have hlog4 : Real.log (4:ℝ) ≤ 3 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    norm_num at hh
    exact hh
  have hlogz : Real.log z ≤ 2*Real.log r := by
    have hh := Real.log_le_log hz hzupper
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne'] at hh
    linarith only [hh,hlog2,hL]
  have hlogroles : Real.log roles ≤ 4*Real.log z := by
    have hh := Real.log_le_log hrolespos hrolesupper
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh
  have hlog : Real.log (4*roles) ≤ 11*Real.log r := by
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hrolespos.ne']
    linarith only [hlog4,hlogroles,hlogz,hL]
  have hstar : Real.log r ≤ 2*(r*Real.log r/z) := by
    have hh := mul_le_mul_of_nonneg_right hzupper hL₀
    have hh' : Real.log r ≤ (2*r*Real.log r)/z := (le_div_iff₀ hz).mpr (by nlinarith only [hh])
    convert hh' using 1 <;> ring
  have hstar₀ : 0 ≤ r*Real.log r/z := by positivity
  nlinarith only [hs,hlog,hstar,hstar₀,hq]
end BinaryAdjacencyRank
