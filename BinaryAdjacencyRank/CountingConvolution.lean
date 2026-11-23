module

public import BinaryAdjacencyRank.CountingFourier

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Translation does not change a finite counting sum. -/
theorem sum_sub_right {E : Type*} [AddCommGroup E] [Fintype E] (f : E → ℝ) (y : E) :
    ∑ x : E, f (x - y) = ∑ x : E, f x := by
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => rfl)

/-- Counting convolution is commutative. -/
theorem countingConvolution_comm {E : Type*} [AddCommGroup E] [Fintype E]
    (μ ν : E → ℝ) : countingConvolution μ ν = countingConvolution ν μ := by
  funext x
  apply Fintype.sum_equiv (Equiv.subLeft x)
  intro y
  simp [mul_comm]

/-- The total mass of a counting convolution is the product of the masses. -/
theorem sum_countingConvolution {E : Type*} [AddCommGroup E] [Fintype E]
    (μ ν : E → ℝ) :
    ∑ x : E, countingConvolution μ ν x = (∑ x : E, μ x) * ∑ x : E, ν x := by
  simp only [countingConvolution]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_sub_right, Finset.sum_mul]

/-- Counting convolution preserves nonnegativity. -/
theorem countingConvolution_nonneg {E : Type*} [AddCommGroup E] [Fintype E]
    (μ ν : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (x : E) :
    0 ≤ countingConvolution μ ν x :=
  Finset.sum_nonneg (fun y _ => mul_nonneg (hμ y) (hν (x - y)))

/-- Counting convolution turns binary Fourier transforms into products. -/
theorem countingConvolution_fourier {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (μ ν : E → ℝ) (L : Module.Dual (ZMod 2) E) :
    (∑ x : E, countingConvolution μ ν x * binarySign (L x)) =
      (∑ x : E, μ x * binarySign (L x)) * ∑ x : E, ν x * binarySign (L x) := by
  have hshift (y : E) : (∑ x : E, ν (x - y) * binarySign (L x)) =
      binarySign (L y) * ∑ x : E, ν x * binarySign (L x) := by
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.subRight y)
    intro x
    simp only [Equiv.subRight_apply, ZModModule.sub_eq_add, map_add, binarySign_add]
    have hs := binarySign_sq (L y)
    linear_combination -(ν (x + y) * binarySign (L x)) * hs
  simp only [countingConvolution, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hshift]

end BinaryAdjacencyRank
