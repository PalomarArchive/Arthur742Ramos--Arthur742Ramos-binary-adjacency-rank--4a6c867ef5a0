module

public import BinaryAdjacencyRank.RademacherMGF
public import BinaryAdjacencyRank.FiniteSubgaussianTail

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Uniform physical two-sided tail bound when the squared coefficient
sum is at most two. The denominator counts every sign assignment. -/
theorem rademacher_physical_abs_tail (n : ℕ) (a : Fin n → ℝ)
    (hvariance : (∑ i, a i ^ 2) ≤ 2) (ε : ℝ) (hε : 0 ≤ ε) :
    ((Finset.univ.filter (fun ω : Fin n → ZMod 2 =>
      ε ≤ |∑ i, a i * binarySign (ω i)|)).card : ℝ) / (2 : ℝ) ^ n ≤
      2 * Real.exp (-ε ^ 2 / 4) := by
  have hpower : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let μ : (Fin n → ZMod 2) → ℝ := fun _ => 1 / (2 : ℝ) ^ n
  let X : (Fin n → ZMod 2) → ℝ := fun ω => ∑ i, a i * binarySign (ω i)
  have hmgf (t : ℝ) : (∑ ω : Fin n → ZMod 2, μ ω * Real.exp (t * X ω)) ≤ Real.exp (t ^ 2) := by
    calc
      _ = (∑ ω : Fin n → ZMod 2, Real.exp (t * (∑ i, a i * binarySign (ω i)))) / (2 : ℝ) ^ n := by
        simp only [μ, X, one_div_mul_eq_div, ← Finset.sum_div]
      _ ≤ _ := (div_le_iff₀ hpower).mpr
        (by simpa only [mul_comm] using rademacher_exponential_sum_le_variance_two n a hvariance t)
  have hh := finite_subgaussian_abs_tail μ X (by intro ω; dsimp [μ]; positivity) hmgf ε hε
  have hevent : (∑ ω : Fin n → ZMod 2, if ε ≤ |X ω| then μ ω else 0) =
      ((Finset.univ.filter (fun ω : Fin n → ZMod 2 => ε ≤ |X ω|)).card : ℝ) / (2 : ℝ) ^ n := by
    simp only [μ, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hevent] at hh
  exact hh

end BinaryAdjacencyRank
