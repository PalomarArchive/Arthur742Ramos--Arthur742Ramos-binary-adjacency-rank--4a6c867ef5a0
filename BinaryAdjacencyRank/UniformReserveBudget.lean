module

public import BinaryAdjacencyRank.UniformFourierBanks

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- A fixed power z^p with p<1 is eventually at most εz, stated using
exp(p log z) so that the trace dimension bound uses the same expression. -/
theorem eventually_exp_log_le_mul (p ε : ℝ) (hp : p < 1) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, Real.exp (p * Real.log z) ≤ ε * z := by
  have hlog := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (-Real.log ε / (1 - p)))
  filter_upwards [hlog, eventually_gt_atTop (0 : ℝ)] with z hz hzpos
  have hh := (div_le_iff₀ (by linarith only [hp] : 0 < 1 - p)).mp hz
  calc
    _ ≤ Real.exp (Real.log ε + Real.log z) := Real.exp_le_exp.mpr (by linarith only [hh])
    _ = _ := by rw [Real.exp_add, Real.exp_log hε, Real.exp_log hzpos]

/-- One threshold makes the physical bad-row count smaller than every
large bank's available trace mass, uniformly over polynomially many banks,
sublinear trace dimensions, small spectra and regular order at most z². -/
theorem eventually_uniform_reserve_budget (a : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ (r s P B ε : ℝ) (k : ℕ),
      0 ≤ r → r ≤ z ^ 2 → 0 ≤ s → s ≤ Real.exp (z / 10) →
      0 < P → P ≤ z ^ a → Real.exp ((9 / 10 : ℝ) * z) ≤ 2 * P * B →
      (k : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * Real.log z) → ε ≤ 1 / 2 →
      (2 * r) * ((2 : ℝ) ^ k * s ^ 2) * (2 : ℝ) ^ k < (1 - ε) * B := by
  filter_upwards [eventually_power_le_exp (a + 2) (1 / 100) (by norm_num),
    eventually_exp_log_le_mul (9 / 10) (1 / 100) (by norm_num) (by norm_num),
    eventually_ge_atTop (800 : ℝ)] with z hpoly hdim hz
  intro r s P B ε k hr₀ hr hs₀ hs hP hPpoly hB hk hε
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) hz
  have hBpos : 0 < B := by nlinarith only [hB, Real.exp_pos ((9 / 10 : ℝ) * z), hP]
  have hkz : (k : ℝ) ≤ z / 100 := by linarith only [hk.trans hdim]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hpow : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo k
  have hsquare : s ^ 2 ≤ Real.exp (z / 5) := by
    have hh := pow_le_pow_left₀ hs₀ hs 2
    have heq : Real.exp (z / 10) ^ 2 = Real.exp (z / 5) := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    rwa [heq] at hh
  let bad := (2 * r) * ((2 : ℝ) ^ k * s ^ 2) * (2 : ℝ) ^ k
  have hbad : bad ≤ 2 * z ^ 2 * Real.exp (2 * (k : ℝ) + z / 5) := by
    calc
      _ ≤ (2 * z ^ 2) * (Real.exp (k : ℝ) * Real.exp (z / 5)) * Real.exp (k : ℝ) :=
        mul_le_mul (mul_le_mul (by nlinarith only [hr])
          (mul_le_mul hpow hsquare (sq_nonneg s) (Real.exp_pos _).le)
          (by positivity) (by positivity)) hpow (by positivity) (by positivity)
      _ = (2 * z ^ 2) * (Real.exp (k : ℝ) * Real.exp (z / 5) * Real.exp (k : ℝ)) := by ring
      _ = _ := by
        have heq : Real.exp (k : ℝ) * Real.exp (z / 5) * Real.exp (k : ℝ) =
            Real.exp (2 * (k : ℝ) + z / 5) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [heq]
  have hscaled : (4 * P) * bad ≤
      8 * z ^ (a + 2) * Real.exp (2 * (k : ℝ) + z / 5) := by
    calc
      _ ≤ (4 * P) * (2 * z ^ 2 * Real.exp (2 * (k : ℝ) + z / 5)) :=
        mul_le_mul_of_nonneg_left hbad (by positivity)
      _ = (8 * z ^ 2 * Real.exp (2 * (k : ℝ) + z / 5)) * P := by ring
      _ ≤ (8 * z ^ 2 * Real.exp (2 * (k : ℝ) + z / 5)) * z ^ a :=
        mul_le_mul_of_nonneg_left hPpoly (by positivity)
      _ = _ := by rw [pow_add]; ring
  have height : (8 : ℝ) ≤ Real.exp (z / 100) := by
    linarith only [Real.add_one_le_exp (z / 100), hz]
  have hfinal : (4 * P) * bad < Real.exp ((9 / 10 : ℝ) * z) := by
    calc
      _ ≤ 8 * z ^ (a + 2) * Real.exp (2 * (k : ℝ) + z / 5) := hscaled
      _ ≤ Real.exp (z / 100) * Real.exp ((1 / 100 : ℝ) * z) *
          Real.exp (2 * (k : ℝ) + z / 5) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul height hpoly (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (z / 100 + (1 / 100 : ℝ) * z + (2 * (k : ℝ) + z / 5)) := by
        rw [← Real.exp_add, ← Real.exp_add]
      _ < _ := Real.exp_lt_exp.mpr (by linarith only [hkz, hzpos])
  have hcross : (2 * P) * (2 * bad) < (2 * P) * B := by
    nlinarith only [hfinal.trans_le hB]
  have hhalf : 2 * bad < B := (mul_lt_mul_iff_of_pos_left (by positivity : 0 < 2 * P)).mp hcross
  have hright : B / 2 ≤ (1 - ε) * B := by
    have hh := mul_le_mul_of_nonneg_right hε hBpos.le
    nlinarith only [hh]
  exact (by linarith only [hhalf] : bad < B / 2).trans_le hright

end BinaryAdjacencyRank
