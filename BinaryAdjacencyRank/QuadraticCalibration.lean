module
public import BinaryAdjacencyRank.Foundations
public import Mathlib.Topology.Order.IntermediateValue
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The smaller nonnegative calibration root is bounded by twice the
constant error divided by the positive linear coefficient. -/
theorem exists_small_quadratic_root (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B)
    (hsmall : 4 * A ≤ B ^ 2) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 2 * A / B ∧ -A + B * p - p ^ 2 = 0 := by
  let P := 2 * A / B
  have hP : 0 ≤ P := by positivity
  have hBP : B * P = 2 * A := by dsimp [P]; field_simp
  have hP₂ : P ^ 2 ≤ A := by
    dsimp [P]
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hB)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsmall hA]
  have hc : Continuous (fun p : ℝ => -A + B * p - p ^ 2) := by fun_prop
  have hleft : -A + B * 0 - (0 : ℝ) ^ 2 ≤ 0 := by linarith only [hA]
  have hright : 0 ≤ -A + B * P - P ^ 2 := by linarith only [hBP, hP₂]
  have hmem : (0 : ℝ) ∈ Set.Icc (-A + B * 0 - (0 : ℝ) ^ 2) (-A + B * P - P ^ 2) := ⟨hleft, hright⟩
  obtain ⟨p, hp, heq⟩ := intermediate_value_Icc hP hc.continuousOn hmem
  exact ⟨p, hp.1, hp.2, heq⟩

/-- A nonnegative real has a nonnegative integer of any prescribed
additive parity within one. -/
theorem exists_nat_parity_rounding (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    ∃ n : ℕ, Even (k + n) ∧ |(n : ℝ) - x| ≤ 1 := by
  let a := ⌊x⌋₊
  have ha : (a : ℝ) ≤ x := Nat.floor_le hx
  have hxa : x < (a : ℝ) + 1 := Nat.lt_floor_add_one x
  by_cases h : Even (k + a)
  · refine ⟨a, h, (abs_le).mpr ?_⟩
    constructor <;> linarith only [ha, hxa]
  · refine ⟨a + 1, ?_, (abs_le).mpr ?_⟩
    · simpa only [← Nat.add_assoc, Nat.even_add_one] using h
    · push_cast
      constructor <;> linarith only [ha, hxa]

/-- Rounding the calibration parameter by one changes its quadratic
error by an explicit first-order bound. -/
theorem quadratic_calibration_rounding_bound (A B p q : ℝ)
    (hp : -A + B * p - p ^ 2 = 0) (hround : |q - p| ≤ 1) :
    |-A + B * q - q ^ 2| ≤ |B| + 2 * |p| + 1 := by
  have heq : -A + B * q - q ^ 2 = (q - p) * (B - 2 * p - (q - p)) := by
    nlinarith only [hp]
  rw [heq, abs_mul]
  calc
    |q - p| * |B - 2 * p - (q - p)| ≤ 1 * |B - 2 * p - (q - p)| :=
      mul_le_mul_of_nonneg_right hround (abs_nonneg _)
    _ ≤ |B| + 2 * |p| + 1 := by
      have h₁ := abs_sub (B - 2 * p) (q - p)
      have h₂ := abs_sub B (2 * p)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₂
      linarith only [h₁, h₂, hround]
end BinaryAdjacencyRank
