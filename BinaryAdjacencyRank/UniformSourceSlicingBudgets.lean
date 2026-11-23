module
public import BinaryAdjacencyRank.UniformSourceLogBudgets
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The record-dimension square is negligible compared with the actual
packet size, uniformly after the source record and packet estimates. -/
theorem eventually_source_record_square_budget (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ s m : ℝ,
      0 ≤ s → s ≤ Real.exp ((1/100 : ℝ)*Real.log r) →
      Real.exp ((49/100 : ℝ)*Real.log r) ≤ m →
      (s+Real.log r)^2 ≤ ε*m := by
  filter_upwards [eventually_uniform_power_comparison (3/100) (49/100) ε (by norm_num) hε,
    eventually_constant_power_margin 4 (2/100) (3/100) (by norm_num),
    eventually_log_power_margin 1 (1/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with r hsmall h4 hpoly hL
  intro s m hs₀ hs hm
  have hlog : Real.log r ≤ Real.exp ((1/100 : ℝ)*Real.log r) := by simpa only [pow_one] using hpoly
  have hsum : s+Real.log r ≤ 2*Real.exp ((1/100 : ℝ)*Real.log r) := by linarith only [hs,hlog]
  have hsq := pow_le_pow_left₀ (by linarith only [hs₀,hL] : 0 ≤ s+Real.log r) hsum 2
  have hsquare : (s+Real.log r)^2 ≤ 4*Real.exp ((2/100 : ℝ)*Real.log r) := by
    calc
      _ ≤ (2*Real.exp ((1/100 : ℝ)*Real.log r))^2 := hsq
      _ = _ := by
        rw [mul_pow,← Real.exp_nat_mul]
        norm_num only [Nat.cast_ofNat]
        rw [show (2:ℝ)*((1/100)*Real.log r) = (2/100)*Real.log r by ring]
        norm_num

  exact hsmall _ m (hsquare.trans h4) hm

/-- Actual even rounding of sqrt(r)(log r)^6 makes the packet much
larger than the source reference degree error sqrt(r log r). -/
theorem eventually_source_packet_degree_error_budget (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ m : ℝ,
      |m-Real.sqrt r*(Real.log r)^6| ≤ 1 →
      C*Real.sqrt (r*Real.log r) ≤ ε*m := by
  have hInv := Real.tendsto_log_atTop.eventually
    (eventually_inverse_power_budget 5 (by decide) (2*C) ε hε)
  filter_upwards [hInv,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (4:ℝ)] with r hinv hL hr
  intro m hm
  have hr₀ : 0 ≤ r := by linarith only [hr]
  have hroot : 2 ≤ Real.sqrt r := (Real.le_sqrt (by norm_num) hr₀).mpr (by norm_num; exact hr)
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have hL₆ : 1 ≤ (Real.log r)^6 := one_le_pow₀ hL
  have hA : 2 ≤ Real.sqrt r*(Real.log r)^6 := by
    nlinarith only [mul_le_mul_of_nonneg_left hL₆ (Real.sqrt_nonneg r),hroot]
  have hmlower : Real.sqrt r*(Real.log r)^6/2 ≤ m := by
    have hh := (abs_le.mp hm).1
    linarith only [hh,hA]
  have hlogroot : Real.sqrt (Real.log r) ≤ Real.log r :=
    (Real.sqrt_le_left hL₀).mpr (by nlinarith only [hL])
  have hproduct : Real.sqrt (r*Real.log r) ≤ Real.sqrt r*Real.log r := by
    rw [Real.sqrt_mul hr₀]
    exact mul_le_mul_of_nonneg_left hlogroot (Real.sqrt_nonneg r)
  have hCbound : 2*C ≤ ε*(Real.log r)^5 := (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hL) 5)).mp hinv
  have hh := mul_le_mul_of_nonneg_right hCbound (mul_nonneg (Real.sqrt_nonneg r) hL₀)
  have hcentral : C*(Real.sqrt r*Real.log r) ≤ (ε/2)*(Real.sqrt r*(Real.log r)^6) := by
    nlinarith only [hh]
  exact (mul_le_mul_of_nonneg_left hproduct hC).trans
    (hcentral.trans (by nlinarith only [mul_le_mul_of_nonneg_left hmlower hε.le]))
end BinaryAdjacencyRank
