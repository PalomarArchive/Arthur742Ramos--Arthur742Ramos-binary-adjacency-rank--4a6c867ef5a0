module
public import BinaryAdjacencyRank.IntegerTransferCapacity
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Counting two selected vertices for every dense and sparse capacity
unit retains the stated square-root reserve-size order. -/
theorem integer_transfer_reserve_size_bound (t J : ℕ) (ht : 0 < t)
    (C c M : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hM : (t : ℝ) ≤ M)
    (hML : (t : ℝ) * Real.sqrt (Real.log (4 * (t : ℝ) + 4)) ≤ M)
    (hJ : (J : ℝ) ≤ C * t) :
    let K := ⌈M / (c * Real.sqrt (t : ℝ))⌉₊
    let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))⌉₊
    (2 * (J * K + (t - 1) * H) : ℕ) ≤
      2 * (C / c + 2 * Real.sqrt C + C + 1) * M * Real.sqrt (t : ℝ) := by
  have hh := integer_transfer_total_capacity_bound t J ht C c M hC hc hM hML hJ
  dsimp only at *
  have hs : (((t - 1) : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
  have hp := mul_le_mul_of_nonneg_right hs
    (by positivity : (0 : ℝ) ≤ (⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))⌉₊ : ℝ))
  push_cast
  nlinarith only [hh, hp]
end BinaryAdjacencyRank
