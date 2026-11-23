module

public import BinaryAdjacencyRank.CountingConvolution

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Every counting convolution power of a probability weight is nonnegative. -/
theorem countingConvolutionPower_nonneg {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (n : ℕ) :
    ∀ x, 0 ≤ countingConvolutionPower μ n x := by
  induction n with
  | zero => intro x; simp only [countingConvolutionPower]; split_ifs <;> norm_num
  | succ n ih => exact countingConvolution_nonneg _ μ ih hμ

/-- Counting convolution powers preserve total probability mass one. -/
theorem sum_countingConvolutionPower {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) (hmass : ∑ x, μ x = 1) (n : ℕ) :
    ∑ x : E, countingConvolutionPower μ n x = 1 := by
  induction n with
  | zero => simp [countingConvolutionPower]
  | succ n ih => simp only [countingConvolutionPower, sum_countingConvolution, ih, hmass, one_mul]

/-- The Fourier transform of the nth counting convolution power is the
nth power of the Fourier transform, including the zero power. -/
theorem countingConvolutionPower_fourier {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] (μ : E → ℝ) (n : ℕ) (L : Module.Dual (ZMod 2) E) :
    (∑ x : E, countingConvolutionPower μ n x * binarySign (L x)) =
      (∑ x : E, μ x * binarySign (L x)) ^ n := by
  induction n with
  | zero =>
      simp only [countingConvolutionPower, ite_mul, one_mul, zero_mul]
      simp [binarySign]
  | succ n ih => rw [countingConvolutionPower, countingConvolution_fourier, ih, pow_succ]

/-- Parseval for convolution powers in counting normalization. -/
theorem countingConvolutionPower_parseval {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (n : ℕ) :
    (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      (∑ x : E, countingConvolutionPower μ n x ^ 2) =
      ∑ L : Module.Dual (ZMod 2) E, (∑ x : E, μ x * binarySign (L x)) ^ (2 * n) := by
  rw [← counting_fourier_parseval]
  simp only [countingConvolutionPower_fourier, ← pow_mul, Nat.mul_comm]

/-- A nonnegative probability weight has counting squared norm at most one. -/
theorem probability_squared_norm_le_one {E : Type*} [Fintype E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1) :
    ∑ x : E, μ x ^ 2 ≤ 1 := by
  simpa only [hmass, one_pow] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (fun x _ => hμ x)

/-- A probability weight has squared norm at least the inverse of the
ambient cardinality. Multiplying through avoids division at zero. -/
theorem probability_squared_norm_lower {E : Type*} [Fintype E]
    (μ : E → ℝ) (hmass : ∑ x, μ x = 1) :
    1 ≤ (Fintype.card E : ℝ) * ∑ x : E, μ x ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E) μ (fun _ => (1 : ℝ))
  simpa only [mul_one, hmass, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm] using h

/-- The convolution powers obey the exact additive semigroup law. -/
theorem countingConvolutionPower_add {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [Fintype (Module.Dual (ZMod 2) E)]
    (μ : E → ℝ) (m n : ℕ) :
    countingConvolutionPower μ (m + n) =
      countingConvolution (countingConvolutionPower μ m) (countingConvolutionPower μ n) := by
  apply counting_fourier_injective
  intro L
  rw [countingConvolution_fourier]
  simp only [countingConvolutionPower_fourier, pow_add]

end BinaryAdjacencyRank
