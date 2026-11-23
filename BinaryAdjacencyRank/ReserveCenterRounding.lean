module
public import BinaryAdjacencyRank.QuadraticCalibration
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Rounding the root and the common target controls both actual nominal
centers; the ordinary-center formula includes all nonordinary incidences. -/
theorem reserve_nominal_center_rounding_bound (h t s b β p q d : ℝ) (hh : 0 < h)
    (hroot : (h - s - b - p) * ((h + t - 1) / 2 + s / 2 + β + p) -
      h * ((h + t - 1) / 2) + s * t / 2 + 2 * t * β + p * t = 0)
    (hpq : |q - p| ≤ 1)
    (hd : |d - ((h + t - 1) / 2 + s / 2 + β + q)| ≤ 1)
    (hS₀ : 0 ≤ s + b + q) (hS : s + b + q ≤ h) :
    |((h + t - 1) / 2 + ((s + b + q) * d - s * t / 2 - 2 * t * β - q * t) / h) - d| ≤
      (|h - s - b - ((h + t - 1) / 2 + s / 2 + β) + t| + 2 * |p| + 1) / h + 1 := by
  let A₀ := (h + t - 1) / 2
  let d₀ := A₀ + s / 2 + β
  let A := -((h - s - b) * d₀ - h * A₀ + s * t / 2 + 2 * t * β)
  let B := h - s - b - d₀ + t
  have hp : -A + B * p - p ^ 2 = 0 := by
    dsimp [A, B, d₀, A₀]
    nlinarith only [hroot]
  have hq := quadratic_calibration_rounding_bound A B p q hp hpq
  let F := -A + B * q - q ^ 2
  have hF : |F| ≤ |B| + 2 * |p| + 1 := hq
  have hfactor : |(s + b + q) / h - 1| ≤ 1 := by
    have h₀ := div_nonneg hS₀ hh.le
    have h₁ : (s + b + q) / h ≤ 1 := (div_le_one hh).mpr hS
    rw [abs_le]
    constructor <;> linarith only [h₀, h₁]
  have heq : (A₀ + ((s + b + q) * d - s * t / 2 - 2 * t * β - q * t) / h) - d =
      -F / h + ((s + b + q) / h - 1) * (d - (d₀ + q)) := by
    dsimp [F, A, B, d₀, A₀]
    field_simp
    ring
  change |(A₀ + ((s + b + q) * d - s * t / 2 - 2 * t * β - q * t) / h) - d| ≤ _
  rw [heq]
  calc
    _ ≤ |-F / h| + |((s + b + q) / h - 1) * (d - (d₀ + q))| := abs_add_le _ _
    _ ≤ (|B| + 2 * |p| + 1) / h + 1 := by
      apply add_le_add
      · simpa only [abs_div, abs_neg, abs_of_pos hh] using div_le_div_of_nonneg_right hF hh.le
      · rw [abs_mul]
        exact (mul_le_mul hfactor hd (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
    _ = _ := rfl
end BinaryAdjacencyRank
