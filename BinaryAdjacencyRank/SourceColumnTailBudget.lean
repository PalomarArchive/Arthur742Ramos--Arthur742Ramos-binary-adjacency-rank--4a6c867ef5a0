module
public import BinaryAdjacencyRank.UniformSourceLogBudgets
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The literal two half-group Hoeffding errors with an absolute
constant four satisfy the strict simultaneous-column slicing budget. -/
theorem source_two_block_column_tail_budget (r width a b ε : ℝ)
    (hr : 3 ≤ r) (hw : 0 ≤ width) (hwr : width ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2) :
    (1+4*ε)*(width*(2*Real.exp (-(4*Real.sqrt (a*Real.log r))^2/(4*a)))+
      width*(2*Real.exp (-(4*Real.sqrt (b*Real.log r))^2/(4*b)))) < 1 := by
  have hrpos : 0 < r := by linarith only [hr]
  have hL : 0 ≤ Real.log r := Real.log_nonneg (by linarith only [hr])
  have hscale (x : ℝ) (hx : 0 < x) : -(4*Real.sqrt (x*Real.log r))^2/(4*x) = -4*Real.log r := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hx.le hL)]
    field_simp
  rw [hscale a ha,hscale b hb]
  have hcoef : 1+4*ε ≤ 3 := by linarith only [hε₁]
  have h₁ := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ width*(2*Real.exp (-4*Real.log r))+width*(2*Real.exp (-4*Real.log r)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hwr (Real.exp_pos (-4*Real.log r)).le
  have hbound : (1+4*ε)*(width*(2*Real.exp (-4*Real.log r))+width*(2*Real.exp (-4*Real.log r))) ≤
      12*r*Real.exp (-4*Real.log r) := by nlinarith only [h₁,h₂]
  have hexp : Real.exp (-4*Real.log r) = 1/r^4 := by
    rw [show -4*Real.log r = -(4*Real.log r) by ring,Real.exp_neg,
      show (4:ℝ)*Real.log r = (4:ℕ)*Real.log r by norm_num,Real.exp_nat_mul,Real.exp_log hrpos]
    simp only [one_div]
  apply hbound.trans_lt
  rw [hexp]
  have hcube : (27:ℝ) ≤ r^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hr 3
    norm_num at hh
    exact hh
  have hid : 12*r*(1/r^4) = 12/r^3 := by field_simp
  rw [hid]
  apply (div_lt_one (pow_pos hrpos 3)).mpr
  linarith only [hcube]
end BinaryAdjacencyRank
