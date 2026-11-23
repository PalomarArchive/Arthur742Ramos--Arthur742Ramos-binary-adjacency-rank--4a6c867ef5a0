module

public import BinaryAdjacencyRank.RademacherMoments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The physical moment-generating function is the product of the
individual coshes, with its exact 2^n counting normalization. -/
theorem rademacher_exponential_sum (n : ℕ) (a : Fin n → ℝ) (t : ℝ) :
    (∑ ε : Fin n → ZMod 2, Real.exp (t * (∑ i, a i * binarySign (ε i)))) =
      (2 : ℝ) ^ n * ∏ i, Real.cosh (t * a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rademacher_sum_split n a (fun x => Real.exp (t * x))]
    have hpoint (ε : Fin n → ZMod 2) :
        Real.exp (t * (a 0 + ∑ i, a i.succ * binarySign (ε i))) +
          Real.exp (t * (-a 0 + ∑ i, a i.succ * binarySign (ε i))) =
        (2 * Real.cosh (t * a 0)) * Real.exp (t * (∑ i, a i.succ * binarySign (ε i))) := by
      rw [mul_add, mul_add, Real.exp_add, Real.exp_add, Real.cosh_eq]
      have heq : t * -a 0 = -(t * a 0) := by ring
      rw [heq]
      ring
    simp_rw [hpoint]
    rw [← Finset.mul_sum, ih (fun i => a i.succ), Fin.prod_univ_succ, pow_succ]
    ring

/-- Uniform sub-Gaussian moment bound for an arbitrary linear combination
of independent signs, with the sum of coefficient squares retained. -/
theorem rademacher_exponential_sum_le (n : ℕ) (a : Fin n → ℝ) (t : ℝ) :
    (∑ ε : Fin n → ZMod 2, Real.exp (t * (∑ i, a i * binarySign (ε i)))) ≤
      (2 : ℝ) ^ n * Real.exp (t ^ 2 * (∑ i, a i ^ 2) / 2) := by
  rw [rademacher_exponential_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ i : Fin n, Real.exp ((t * a i) ^ 2 / 2) :=
      Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
        (fun i _ => Real.cosh_le_exp_half_sq _)
    _ = Real.exp (∑ i : Fin n, (t * a i) ^ 2 / 2) := by rw [Real.exp_sum]
    _ = _ := by
      congr 1
      rw [← Finset.sum_div]
      simp_rw [mul_pow]
      rw [← Finset.mul_sum]

/-- With squared coefficient sum at most two, the finite sign law has
the same uniform exponential-square MGF estimate for every matching. -/
theorem rademacher_exponential_sum_le_variance_two (n : ℕ) (a : Fin n → ℝ)
    (hvariance : (∑ i, a i ^ 2) ≤ 2) (t : ℝ) :
    (∑ ε : Fin n → ZMod 2, Real.exp (t * (∑ i, a i * binarySign (ε i)))) ≤
      (2 : ℝ) ^ n * Real.exp (t ^ 2) := by
  apply (rademacher_exponential_sum_le n a t).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hvariance (sq_nonneg t)
  linarith only [hh]

end BinaryAdjacencyRank
