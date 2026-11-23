module
public import BinaryAdjacencyRank.UniformCubicSquare
public section
open scoped Classical BigOperators Topology
namespace BinaryAdjacencyRank

/-- The contradiction hypothesis and Ramsey estimate compare the two
logarithmic scales uniformly in the rank factor. -/
theorem contradiction_log_scale_bounds (r z F b A : ℝ)
    (hr : 1 ≤ r) (hz : 1 ≤ z) (hF : 1 ≤ F) (hb : 0 ≤ b) (hA : 0 < A)
    (hrank : r ≤ Real.exp ((1+b/F)*Real.log z)) (hramsey : z ≤ A*r) :
    Real.log r ≤ (1+b/F)*Real.log z ∧ Real.log r ≤ (1+b)*Real.log z ∧
      Real.log z ≤ Real.log A+Real.log r := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hlog := Real.log_le_log hrpos hrank
  rw [Real.log_exp] at hlog
  have hquot : b/F ≤ b := by
    apply (div_le_iff₀ hFpos).mpr
    nlinarith only [hb,hF]
  have hzlog := Real.log_nonneg hz
  have hsecond : Real.log r ≤ (1+b)*Real.log z := by
    have hm := mul_le_mul_of_nonneg_right hquot hzlog
    nlinarith only [hlog,hm]
  refine ⟨hlog,hsecond,?_⟩
  have hh := Real.log_le_log hzpos hramsey
  rwa [Real.log_mul hA.ne' hrpos.ne'] at hh

/-- The graph-order logarithm retains the rank-factor dependent lower
power of the regular-order scale, rather than replacing F by a constant. -/
theorem contradiction_order_lower_scale (r z F b : ℝ)
    (hr : 1 ≤ r) (hz : 1 ≤ z) (hF : 1 ≤ F) (hb : 0 ≤ b) (hbF : b ≤ F)
    (hrank : Real.log r ≤ (1+b/F)*Real.log z) :
    Real.exp ((1-b/F)*Real.log r) ≤ z := by
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hx : 0 ≤ b/F := div_nonneg hb hFpos.le
  have hx₁ : b/F ≤ 1 := (div_le_one hFpos).mpr hbF
  have hm := mul_le_mul_of_nonneg_left hrank (sub_nonneg.mpr hx₁)
  have hsq := mul_nonneg (sq_nonneg (b/F)) (Real.log_nonneg hz)
  have hh : (1-b/F)*Real.log r ≤ Real.log z := by nlinarith only [hm,hsq]
  exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (zero_lt_one.trans_le hz))

/-- The density parameter a=min(z/r,1/10) has the precise small-F loss
needed to compare dyadic Fourier decay with the group-size choice. -/
theorem contradiction_density_parameter_lower (r z F b : ℝ)
    (hr : 1 ≤ r) (hz : 1 ≤ z) (hF : 1 ≤ F) (hb : 0 ≤ b) (hbF : b ≤ F)
    (hrank : Real.log r ≤ (1+b/F)*Real.log z) :
    (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ min (z/r) (1/10 : ℝ) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have he : Real.exp (-(b/F)*Real.log r) ≤ 1 := Real.exp_le_one_iff.mpr (by
    simpa only [neg_mul] using (neg_nonpos.mpr (mul_nonneg (div_nonneg hb (zero_lt_one.trans_le hF).le) (Real.log_nonneg hr))))
  have hratio : Real.exp (-(b/F)*Real.log r) ≤ z/r := by
    calc
      _ = Real.exp ((1-b/F)*Real.log r)/r := by
        rw [show (1-b/F)*Real.log r = -(b/F)*Real.log r + Real.log r by ring,
          Real.exp_add,Real.exp_log hrpos]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (contradiction_order_lower_scale r z F b hr hz hF hb hbF hrank) hrpos.le
  apply le_min
  · have hh : (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ Real.exp (-(b/F)*Real.log r) := by
      nlinarith only [Real.exp_pos (-(b/F)*Real.log r)]
    exact hh.trans hratio
  · nlinarith only [he]

/-- The source density parameter gives a two-sided finite comparison
z asymptotic to a*r, with an absolute Ramsey-dependent constant. -/
theorem density_parameter_scale_comparison (z r A : ℝ) (hz : 0 < z) (hr : 0 < r)
    (hA : 1 ≤ A) (hramsey : z ≤ A*r) :
    0 < min (z/r) (1/10 : ℝ) ∧ min (z/r) (1/10 : ℝ) ≤ 1/10 ∧
      min (z/r) (1/10 : ℝ)*r ≤ z ∧ z ≤ (10*A)*min (z/r) (1/10 : ℝ)*r := by
  refine ⟨lt_min (div_pos hz hr) (by norm_num),min_le_right _ _,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left (z/r) (1/10 : ℝ)) hr.le).trans_eq (div_mul_cancel₀ z hr.ne')
  · by_cases h : z/r ≤ 1/10
    · rw [min_eq_left h]
      have heq : (10*A)*(z/r)*r = 10*A*z := by field_simp
      rw [heq]
      nlinarith only [hA,hz]
    · rw [min_eq_right (le_of_not_ge h)]
      nlinarith only [hramsey]
end BinaryAdjacencyRank
