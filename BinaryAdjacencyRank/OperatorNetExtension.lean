module

public import BinaryAdjacencyRank.Foundations
public import Mathlib.Analysis.Normed.Operator.NormedSpace

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- An upper bound on an epsilon-net controls the full operator norm,
with the explicit factor (1-epsilon)^-1. -/
theorem operator_norm_le_of_sphere_net {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (S : Finset E) (ε M : ℝ) (hε : 0 ≤ ε) (hε₁ : ε < 1) (hM : 0 ≤ M)
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ ε)
    (hupper : ∀ y ∈ S, ‖A y‖ ≤ M) : ‖A‖ ≤ M / (1 - ε) := by
  have hpoint : ∀ x : E, ‖x‖ = 1 → ‖A x‖ ≤ M + ‖A‖ * ε := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hnet x hx
    calc
      _ = ‖A y + A (x - y)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ ‖A y‖ + ‖A (x - y)‖ := norm_add_le _ _
      _ ≤ M + ‖A‖ * ε := add_le_add (hupper y hy)
        ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _)))
  have hh : ‖A‖ ≤ M + ‖A‖ * ε :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) hpoint
  apply (le_div_iff₀ (by linarith only [hε₁] : 0 < 1 - ε)).mpr
  nlinarith only [hh]

/-- Control of a seminorm-like statistic on a finite net extends to the
whole sphere once its differences are controlled by the sampled operator. -/
theorem sphere_statistic_lower_of_net {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (p : E → ℝ) (S : Finset E) (ε M c : ℝ)
    (hε : 0 ≤ ε) (hε₁ : ε < 1) (hM : 0 ≤ M)
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ ε)
    (hupper : ∀ y ∈ S, ‖A y‖ ≤ M) (hlower : ∀ y ∈ S, c ≤ p y)
    (hvariation : ∀ x y : E, |p x - p y| ≤ ‖A (x - y)‖) :
    ∀ x : E, ‖x‖ = 1 → c - M * ε / (1 - ε) ≤ p x := by
  have hA := operator_norm_le_of_sphere_net A S ε M hε hε₁ hM hnet hupper
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hnet x hx
  have hdiff : p y - p x ≤ (M / (1 - ε)) * ε := by
    calc
      _ ≤ |p x - p y| := by
        have hh := neg_le_abs (p x - p y)
        linarith only [hh]
      _ ≤ ‖A (x - y)‖ := hvariation x y
      _ ≤ ‖A‖ * ‖x - y‖ := A.le_opNorm _
      _ ≤ (M / (1 - ε)) * ε := mul_le_mul hA hxy (norm_nonneg _)
        (div_nonneg hM (by linarith only [hε₁]))
  have hh := hlower y hy
  have heq : M * ε / (1 - ε) = (M / (1 - ε)) * ε := by ring
  rw [heq]
  linarith only [hh, hdiff]

end BinaryAdjacencyRank
