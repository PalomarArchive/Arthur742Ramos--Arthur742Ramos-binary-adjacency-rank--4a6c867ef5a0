module

public import BinaryAdjacencyRank.PhysicalMass

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Relative first and second moments control the zero event uniformly in
an arbitrarily small positive target probability p. No lower bound on p
is lost in the error. -/
theorem zero_event_mass_le_of_relative_moments {Ω : Type*} [Fintype Ω]
    (μ Z : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (p ε : ℝ) (hp : 0 < p)
    (hfirst : (1 - ε) * p ≤ ∑ x, μ x * Z x)
    (hsecond : (∑ x, μ x * Z x ^ 2) ≤ (1 + ε) * p ^ 2) :
    (∑ x : Ω, if Z x = 0 then μ x else 0) ≤ 3 * ε := by
  have hvar : (∑ x : Ω, μ x * (Z x - p) ^ 2) =
      (∑ x, μ x * Z x ^ 2) - 2 * p * (∑ x, μ x * Z x) + p ^ 2 := by
    calc
      _ = ∑ x : Ω, (μ x * Z x ^ 2 - 2 * p * (μ x * Z x) + μ x * p ^ 2) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hmass, one_mul]
  have hbad : p ^ 2 * (∑ x : Ω, if Z x = 0 then μ x else 0) ≤
      ∑ x : Ω, μ x * (Z x - p) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    split_ifs with hZ
    · rw [hZ]; ring_nf; exact le_rfl
    · simpa only [mul_zero] using mul_nonneg (hμ x) (sq_nonneg (Z x - p))
  have hmean := mul_le_mul_of_nonneg_left hfirst (by positivity : 0 ≤ 2 * p)
  have hbound : (∑ x : Ω, μ x * (Z x - p) ^ 2) ≤ (3 * ε) * p ^ 2 := by
    rw [hvar]
    nlinarith only [hmean, hsecond]
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hp)).mp
  nlinarith only [hbad, hbound]

end BinaryAdjacencyRank
