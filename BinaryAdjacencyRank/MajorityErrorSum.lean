module

public import BinaryAdjacencyRank.ExponentialTailMoment
public import Mathlib.Data.Nat.Choose.Bounds

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The positive binomial tail is at most twice its first-order scale
when ell*x≤1/2, with an explicit finite geometric majorant. -/
theorem binomial_positive_tail_le (ell : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hsmall : (ell : ℝ) * x ≤ 1 / 2) :
    (∑ j ∈ Finset.range ell, (ell.choose (j + 1) : ℝ) * x ^ (j + 1)) ≤ 2 * ell * x := by
  let y := (ell : ℝ) * x
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hpoint : ∀ j : ℕ, (ell.choose (j + 1) : ℝ) * x ^ (j + 1) ≤ y * (1 / 2 : ℝ) ^ j := by
    intro j
    have hc : (ell.choose (j + 1) : ℝ) ≤ (ell : ℝ) ^ (j + 1) := by
      exact_mod_cast Nat.choose_le_pow ell (j + 1)
    calc
      _ ≤ (ell : ℝ) ^ (j + 1) * x ^ (j + 1) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = y ^ (j + 1) := (mul_pow _ _ _).symm
      _ = y * y ^ j := by rw [pow_succ]; ring
      _ ≤ y * (1 / 2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hsmall j) hy
  calc
    _ ≤ ∑ j ∈ Finset.range ell, y * (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum (fun j _ => hpoint j)
    _ = y * (∑ j ∈ Finset.range ell, (1 / 2 : ℝ) ^ j) := (Finset.mul_sum _ _ _).symm
    _ ≤ y * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le ell) hy
    _ = _ := by dsimp [y]; ring

/-- Summation of all nonconstant majority-coset errors with the exact
binary character-count factor. This keeps the exceptional-dimension cost
2^(w(ell-1)) outside the small geometric tail. -/
theorem majority_error_sum_bound (ell a w : ℕ) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hsmall : (ell : ℝ) * ((2 : ℝ) ^ a * δ) ≤ 1 / 2) :
    (∑ j ∈ Finset.range ell, (ell.choose (j + 1) : ℝ) *
      (2 : ℝ) ^ (w * (ell - 1) + a * (j + 1)) * M * δ ^ (j + 1)) ≤
      2 * (2 : ℝ) ^ (w * (ell - 1)) * M * ell * (2 : ℝ) ^ a * δ := by
  have htail := binomial_positive_tail_le ell ((2 : ℝ) ^ a * δ) (by positivity) hsmall
  have heq :
      (∑ j ∈ Finset.range ell, (ell.choose (j + 1) : ℝ) *
        (2 : ℝ) ^ (w * (ell - 1) + a * (j + 1)) * M * δ ^ (j + 1)) =
      ((2 : ℝ) ^ (w * (ell - 1)) * M) *
        (∑ j ∈ Finset.range ell, (ell.choose (j + 1) : ℝ) * ((2 : ℝ) ^ a * δ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add, pow_mul, mul_pow]
    ring
  rw [heq]
  have hh := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ (2 : ℝ) ^ (w * (ell - 1)) * M)
  nlinarith only [hh]

end BinaryAdjacencyRank
