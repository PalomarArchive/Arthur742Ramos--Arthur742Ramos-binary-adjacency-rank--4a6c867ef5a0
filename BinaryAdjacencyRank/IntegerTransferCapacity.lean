module

public import BinaryAdjacencyRank.TransferCapacity

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Under the explicit reserve-size regime, dense and sparse rounding
capacities together have total O(M sqrt(t)), with an absolute expression
in the frame constants. -/
theorem integer_transfer_total_capacity_bound (t J : ℕ) (ht : 0 < t)
    (C c M : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hM : (t : ℝ) ≤ M)
    (hML : (t : ℝ) * Real.sqrt (Real.log (4 * (t : ℝ) + 4)) ≤ M)
    (hJ : (J : ℝ) ≤ C * t) :
    let K := ⌈M / (c * Real.sqrt (t : ℝ))⌉₊
    let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))⌉₊
    (J : ℝ) * K + (t : ℝ) * H ≤
      (C / c + 2 * Real.sqrt C + C + 1) * M * Real.sqrt (t : ℝ) := by
  let Q := Real.log (4 * (t : ℝ) + 4)
  let K := ⌈M / (c * Real.sqrt (t : ℝ))⌉₊
  let H := ⌈Real.sqrt (4 * (J : ℝ) * Q)⌉₊
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : (0 : ℝ) ≤ t := by positivity
  have hM₀ : 0 ≤ M := ht₀.trans hM
  have hQ : 0 ≤ Q := Real.log_nonneg (by linarith only [ht₀])
  have harg : 4 * (J : ℝ) * Q ≤ 4 * (C * t) * Q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by norm_num)) hQ
  have hgsq : (2 * Real.sqrt C * Real.sqrt (t : ℝ) * Real.sqrt Q) ^ 2 = 4 * (C * t) * Q := by
    simp only [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt ht₀, Real.sq_sqrt hQ]
    ring
  have hroot : Real.sqrt (4 * (J : ℝ) * Q) ≤ 2 * Real.sqrt C * Real.sqrt (t : ℝ) * Real.sqrt Q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [hgsq]
    exact harg
  have hH : (H : ℝ) ≤ 2 * Real.sqrt C * Real.sqrt (t : ℝ) * Real.sqrt Q + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (add_le_add hroot le_rfl)
  have hsparse : (t : ℝ) * H ≤ 2 * Real.sqrt C * M * Real.sqrt (t : ℝ) + t := by
    have hh := mul_le_mul_of_nonneg_left hH ht₀
    have hm := mul_le_mul_of_nonneg_left hML
      (by positivity : 0 ≤ 2 * Real.sqrt C * Real.sqrt (t : ℝ))
    change (t : ℝ) * Real.sqrt Q ≤ M at hML
    nlinarith only [hh, hm]
  have hdense := balanced_transfer_total_capacity t J ht C c M hC hc hM₀ hJ
  have hroot₁ : 1 ≤ Real.sqrt (t : ℝ) := Real.one_le_sqrt.mpr htR
  have hMroot : (t : ℝ) ≤ M * Real.sqrt (t : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hroot₁ hM₀
    linarith only [hM, hh]
  have hrest : C * t + t ≤ (C + 1) * M * Real.sqrt (t : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hMroot (by linarith only [hC] : 0 ≤ C + 1)
    nlinarith only [hh]
  dsimp only
  change (J : ℝ) * K + (t : ℝ) * H ≤ _
  change (J : ℝ) * K ≤ (C / c) * M * Real.sqrt (t : ℝ) + C * t at hdense
  nlinarith only [hdense, hsparse, hrest]

end BinaryAdjacencyRank
