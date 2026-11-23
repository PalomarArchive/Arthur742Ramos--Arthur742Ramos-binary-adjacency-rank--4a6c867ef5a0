module
public import BinaryAdjacencyRank.PacketRecordCount
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual four-record count has its exponential bound on the
literal regular-order logarithmic scale used in terminal refinement. -/
theorem packet_record_regular_scale_bound (H m d r : ℕ) (C : ℝ)
    (hr : 2 ≤ r) (hC : 0 ≤ C) (hH : H ≤ 2*r) (hm : m ≤ r)
    (hd : (d:ℝ) ≤ C*(r:ℝ)*Real.log (r:ℝ)) :
    (((m+1)^H*(H+1)^m*2^(d+m):ℕ):ℝ) ≤
      Real.exp ((2*(C+5))*(r:ℝ)*Real.log (r:ℝ)) := by
  have hr₂ : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0:ℝ) < r := by linarith only [hr₂]
  have hlogup : Real.log ((r:ℝ)+2) ≤ 2*Real.log (r:ℝ) := by
    have hsize : (r:ℝ)+2 ≤ (r:ℝ)^2 := by nlinarith only [hr₂]
    have hh := Real.log_le_log (by positivity : 0 < (r:ℝ)+2) hsize
    rwa [Real.log_pow] at hh
  have hloglo : Real.log (r:ℝ) ≤ Real.log ((r:ℝ)+2) :=
    Real.log_le_log hrpos (by linarith only [hr₂])
  have hdim := mul_le_mul_of_nonneg_left hloglo (show 0 ≤ C*(r:ℝ) by positivity)
  have hcount := packet_record_exponential_bound H m d r C hC hH hm (hd.trans hdim)
  apply hcount.trans (Real.exp_le_exp.mpr ?_)
  have hh := mul_le_mul_of_nonneg_left hlogup (show 0 ≤ (C+5)*(r:ℝ) by positivity)
  nlinarith only [hh]
end BinaryAdjacencyRank
