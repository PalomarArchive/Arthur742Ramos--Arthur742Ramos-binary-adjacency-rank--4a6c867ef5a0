module
public import BinaryAdjacencyRank.BinaryPanelTotals
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Every power through L squared has balanced power-of-two factors bounded by L. -/
theorem exists_balanced_power_two_factors (k j : ℕ) (hj : j ≤ 2 * k) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p ≤ 2 ^ k ∧ q ≤ 2 ^ k ∧
      p * q = 2 ^ j ∧ p ≤ q ∧ q ≤ 2 * p := by
  refine ⟨2 ^ (j / 2), 2 ^ (j - j / 2), by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · gcongr
    omega
  · gcongr
    omega
  · rw [← pow_add]
    congr 1
    omega
  · gcongr
    omega
  · calc
      2 ^ (j - j / 2) ≤ 2 ^ (j / 2 + 1) := by gcongr; omega
      _ = 2 * 2 ^ (j / 2) := by rw [pow_succ]; omega

/-- Exact total side sizes for the lower binary panel denominations. -/
theorem lower_binary_panel_side_sum (k : ℕ) :
    (∑ j ∈ Finset.range (2 * k), (2 ^ (j / 2) + 2 ^ (j - j / 2))) = 5 * (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h₀ : (2 * k) / 2 = k := by omega
    have h₁ : (2 * k + 1) / 2 = k := by omega
    have h₂ : 2 * k - k = k := by omega
    have h₃ : 2 * k + 1 - k = k + 1 := by omega
    rw [h₀, h₁, h₂, h₃, pow_succ]
    have hp : 0 < 2 ^ k := by positivity
    omega

/-- With L comparable to t, lower denominations and the repeated top
panel have total selected size O(t+M), with an explicit constant. -/
theorem binary_panel_size_bound (t k : ℕ) (ht : 0 < t) (M : ℝ) (hM : 0 ≤ M)
    (hLlow : (t : ℝ) / 16 ≤ (2 : ℝ) ^ k)
    (hLhigh : (2 : ℝ) ^ k ≤ (t : ℝ) / 8) :
    let L := (2 : ℝ) ^ k
    let m := ⌈(t : ℝ) * M / (2 * L ^ 2)⌉₊
    2 * (5 * (L - 1)) + 4 * L * m ≤ 32 * M + 2 * t := by
  let L := (2 : ℝ) ^ k
  have hL : 0 < L := by positivity
  have hm : (⌈(t : ℝ) * M / (2 * L ^ 2)⌉₊ : ℝ) ≤
      (t : ℝ) * M / (2 * L ^ 2) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hh := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * L)
  have hratio : 4 * L * ((t : ℝ) * M / (2 * L ^ 2)) = 2 * t * M / L := by
    field_simp
    ring
  rw [mul_add, hratio] at hh
  have hmain : 2 * (t : ℝ) * M / L ≤ 32 * M := by
    apply (div_le_iff₀ hL).mpr
    have hbound : (t : ℝ) ≤ 16 * L := by dsimp [L]; linarith only [hLlow]
    nlinarith only [mul_le_mul_of_nonneg_right hbound hM]
  have hrest : 14 * L ≤ 2 * t := by dsimp [L]; linarith only [hLhigh]
  dsimp only
  change 2 * (5 * (L - 1)) + 4 * L * (⌈(t : ℝ) * M / (2 * L ^ 2)⌉₊ : ℝ) ≤ _
  nlinarith only [hh, hmain, hrest]
end BinaryAdjacencyRank
