module

public import BinaryAdjacencyRank.StatementDefinitions

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A finite exponential envelope suffices for the Fourier-bank union bound.
Both the number of banks and the row dimension may be as large as exp(z/20),
while the physical reservoir has size at least exp(9z/10). -/
theorem fourier_bank_budget_of_exponential_bounds (N P z : ℝ) (d : ℕ)
    (hz : 1000 ≤ z) (hN : Real.exp ((9 / 10 : ℝ) * z) ≤ N)
    (hP₀ : 0 < P) (hP : P ≤ Real.exp (z / 20))
    (hd : (d : ℝ) ≤ Real.exp (z / 20)) :
    2 * P * ((2 : ℝ) ^ d + 1) *
      Real.exp (- ((Real.exp (-z / 10) / 4) * N / P) ^ 2 / (2 * N)) < 1 := by
  have hz₀ : 0 ≤ z := by linarith only [hz]
  have hN₀ : 0 < N := (Real.exp_pos _).trans_le hN
  let B := Real.exp (z / 20)
  have hB : 0 < B := Real.exp_pos _
  have hB₁ : 1 ≤ B := by
    change 1 ≤ Real.exp (z / 20)
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  let q := ((Real.exp (-z / 10) / 4) * N / P) ^ 2 / (2 * N)
  have hquot (e : ℝ) : (e * N / P) ^ 2 / (2 * N) = e ^ 2 * N / (2 * P ^ 2) := by
    field_simp
  have heps : (Real.exp (-z / 10) / 4) ^ 2 = Real.exp (-z / 5) / 16 := by
    rw [show -z / 5 = -z / 10 + -z / 10 by ring, Real.exp_add, div_pow]
    ring
  have hqeq : q = Real.exp (-z / 5) * N / (32 * P ^ 2) := by
    dsimp [q]
    rw [hquot, heps]
    field_simp <;> norm_num
  have hPsq : P ^ 2 ≤ Real.exp (z / 10) := by
    have hh := pow_le_pow_left₀ hP₀.le hP 2
    have he : Real.exp (z / 20) ^ 2 = Real.exp (z / 10) := by
      rw [show z / 10 = z / 20 + z / 20 by ring, Real.exp_add]
      ring
    rwa [he] at hh
  have hcalc : (Real.exp (-z / 5) * Real.exp ((9 / 10 : ℝ) * z)) /
      (32 * Real.exp (z / 10)) = Real.exp ((3 / 5 : ℝ) * z) / 32 := by
    calc
      _ = (Real.exp (-z / 5) * Real.exp ((9 / 10 : ℝ) * z) / Real.exp (z / 10)) / 32 := by ring
      _ = Real.exp ((-z / 5 + (9 / 10 : ℝ) * z) - z / 10) / 32 := by
        rw [Real.exp_sub, Real.exp_add]
      _ = _ := by rw [show (-z / 5 + (9 / 10 : ℝ) * z) - z / 10 = (3 / 5 : ℝ) * z by ring]
  have hq : Real.exp ((3 / 5 : ℝ) * z) / 32 ≤ q := by
    rw [hqeq, ← hcalc]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le) (by positivity)
      (mul_le_mul_of_nonneg_left hPsq (by norm_num))
  have hbig : 160 < Real.exp ((11 / 20 : ℝ) * z) := by
    have hh := Real.add_one_le_exp ((11 / 20 : ℝ) * z)
    linarith only [hh, hz]
  have hscale := mul_lt_mul_of_pos_right hbig hB
  have hexp : Real.exp ((11 / 20 : ℝ) * z) * B = Real.exp ((3 / 5 : ℝ) * z) := by
    dsimp [B]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hscale
  have hqbig : 5 * B < q := by linarith only [hscale, hq]
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hh]
  have hpow : (2 : ℝ) ^ d ≤ Real.exp B := by
    calc
      _ = Real.exp ((d : ℝ) * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ Real.exp (d : ℝ) := Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) d)
        simpa only [mul_one] using hh)
      _ ≤ _ := Real.exp_le_exp.mpr hd
  have hpow₁ : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by have hh := Real.add_one_le_exp 3; linarith only [hh]
  have hpre : 2 * P * ((2 : ℝ) ^ d + 1) ≤ Real.exp (5 * B) := by
    have hsum : (2 : ℝ) ^ d + 1 ≤ 2 * Real.exp B := by linarith only [hpow₁, hpow]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 2)) hsum
      (by positivity) (by positivity)
    have hpre₁ : 2 * P * ((2 : ℝ) ^ d + 1) ≤ 4 * B * Real.exp B := by nlinarith only [hm]
    have hpre₂ : 4 * B * Real.exp B ≤ Real.exp (3 + z / 20 + B) := by
      have hh := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ B * Real.exp B)
      have he : Real.exp 3 * (B * Real.exp B) = Real.exp (3 + z / 20 + B) := by
        dsimp [B]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      nlinarith only [hh, he]
    have hzexp : z / 20 ≤ B := by
      have hh := Real.add_one_le_exp (z / 20)
      linarith only [hh]
    have harg : 3 + z / 20 + B ≤ 5 * B := by linarith only [hzexp, hB₁]
    exact hpre₁.trans (hpre₂.trans (Real.exp_le_exp.mpr harg))
  have hneg : - ((Real.exp (-z / 10) / 4) * N / P) ^ 2 / (2 * N) = -q := by
    dsimp [q]
    ring
  rw [hneg]
  calc
    _ ≤ Real.exp (5 * B) * Real.exp (-q) := mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
    _ = Real.exp (5 * B - q) := by rw [← Real.exp_add]; rfl
    _ < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith only [hqbig])

end BinaryAdjacencyRank
