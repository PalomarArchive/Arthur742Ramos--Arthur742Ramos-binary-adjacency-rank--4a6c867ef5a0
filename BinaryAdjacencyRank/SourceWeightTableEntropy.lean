module
public import BinaryAdjacencyRank.UniformSourceLogBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The actual weight/table family logarithm is controlled by the
source square budget, including a finite ceiling allowance in D. -/
theorem source_weight_table_entropy_square_bound (r m s D J K : ℝ)
    (hr : 0 < r) (hL : 1 ≤ Real.log r) (hm : 0 ≤ m) (hmr : m ≤ r)
    (hs : 0 ≤ s) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hD : D ≤ K*(s+Real.log r)) (hJD : J ≤ s*D) :
    Real.log (m+1)+J*Real.log 2 ≤ (K+2)*(s+Real.log r)^2 := by
  have hr₁ : 1 ≤ r := (Real.log_nonneg_iff hr).mp (by linarith only [hL])
  have hlog₂ : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [hh]
  have hlogm : Real.log (m+1) ≤ 2*Real.log r := by
    have hh : m+1 ≤ 2*r := by linarith only [hmr,hr₁]
    have hh' := Real.log_le_log (by linarith only [hm] : 0 < m+1) hh
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne'] at hh'
    linarith only [hh',hlog₂,hL]
  have hsum : 0 ≤ s+Real.log r := by linarith only [hs,hL]
  have hJbound : J ≤ K*(s+Real.log r)^2 := by
    have hh := mul_le_mul_of_nonneg_left hD hs
    have hh' : s ≤ s+Real.log r := by linarith only [hL]
    have hh'' := mul_le_mul_of_nonneg_right hh' (mul_nonneg hK hsum)
    nlinarith only [hJD,hh,hh'']
  have hlogJ : J*Real.log 2 ≤ J := by nlinarith only [mul_le_mul_of_nonneg_left hlog₂ hJ]
  have hLsq : Real.log r ≤ (s+Real.log r)^2 := by
    have hh : 1 ≤ s+Real.log r := by linarith only [hs,hL]
    have hh' : Real.log r ≤ s+Real.log r := by linarith only [hs]
    nlinarith only [hh,hh']
  nlinarith only [hlogm,hlogJ,hJbound,hLsq]

/-- The finite source square ratio implies exactly the entropy bound
needed by simultaneous replacement over every weight and frozen table. -/
theorem source_weight_table_entropy_budget (ell θ r m s D J K : ℝ)
    (hell : 0 ≤ ell) (hθ : 0 < θ) (hr : 0 < r) (hL : 1 ≤ Real.log r)
    (hm : 0 ≤ m) (hmr : m ≤ r) (hs : 0 ≤ s) (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hD : D ≤ K*(s+Real.log r)) (hJD : J ≤ s*D)
    (hsquare : ell*(s+Real.log r)^2/θ ≤ 1/(32*(K+2))) :
    ell*Real.log (m+1)+ell*J*Real.log 2 ≤ θ/32 := by
  have hbound := source_weight_table_entropy_square_bound r m s D J K hr hL hm hmr hs hJ hK hD hJD
  have htimes := mul_le_mul_of_nonneg_left hbound hell
  have hsq := (div_le_iff₀ hθ).mp hsquare
  have hKpos : 0 < K+2 := by linarith only [hK]
  have hsq' := mul_le_mul_of_nonneg_left hsq hKpos.le
  have hid : (K+2)*((1/(32*(K+2)))*θ) = θ/32 := by field_simp
  rw [hid] at hsq'
  nlinarith only [htimes,hsq']
end BinaryAdjacencyRank
