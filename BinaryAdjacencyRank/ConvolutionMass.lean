module

public import BinaryAdjacencyRank.ConvolutionPowers

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Convolving with a probability weight preserves any uniform bound on
masses of translates of a set, in particular on every subspace coset. -/
theorem countingConvolution_translate_mass_le {E : Type*} [AddCommGroup E] [Fintype E]
    (μ ν : E → ℝ) (S : Set E) (M : ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hνmass : ∑ x, ν x = 1)
    (hμ : ∀ a, (∑ x : E, if x - a ∈ S then μ x else 0) ≤ M) (a : E) :
    (∑ x : E, if x - a ∈ S then countingConvolution μ ν x else 0) ≤ M := by
  have hshift (y : E) :
      (∑ x : E, if x - a ∈ S then μ (x - y) else 0) =
      ∑ x : E, if x - (a - y) ∈ S then μ x else 0 := by
    apply Fintype.sum_equiv (Equiv.subRight y)
    intro x
    simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]
  rw [countingConvolution_comm μ ν]
  calc
    _ = ∑ y : E, ν y * ∑ x : E, if x - a ∈ S then μ (x - y) else 0 := by
      simp only [countingConvolution, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> simp
    _ ≤ ∑ y : E, ν y * M := Finset.sum_le_sum (fun y _ =>
      mul_le_mul_of_nonneg_left (by rw [hshift]; exact hμ _) (hν y))
    _ = M := by rw [← Finset.sum_mul, hνmass, one_mul]

/-- Every positive convolution power inherits the original bound on
masses of translates. The zeroth power is intentionally excluded. -/
theorem countingConvolutionPower_translate_mass_le {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) (S : Set E) (M : ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hmass : ∑ x, μ x = 1)
    (hbound : ∀ a, (∑ x : E, if x - a ∈ S then μ x else 0) ≤ M) (n : ℕ) (a : E) :
    (∑ x : E, if x - a ∈ S then countingConvolutionPower μ (n + 1) x else 0) ≤ M := by
  rw [countingConvolutionPower, countingConvolution_comm]
  exact countingConvolution_translate_mass_le μ (countingConvolutionPower μ n) S M
    (countingConvolutionPower_nonneg μ hμ n) (sum_countingConvolutionPower μ hmass n) hbound a

/-- Averaging translates cannot increase the counting squared norm. -/
theorem countingConvolution_squared_norm_le {E : Type*} [AddCommGroup E] [Fintype E]
    (μ ν : E → ℝ) (hν : ∀ x, 0 ≤ ν x) (hmass : ∑ x, ν x = 1) :
    ∑ x : E, countingConvolution μ ν x ^ 2 ≤ ∑ x : E, μ x ^ 2 := by
  have hpoint (x : E) : countingConvolution ν μ x ^ 2 ≤ ∑ y : E, ν y * μ (x - y) ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset E)
      (fun y _ => hν y) (fun y _ => mul_nonneg (hν y) (sq_nonneg (μ (x - y))))
      (fun y _ => (by ring : (ν y * μ (x - y)) ^ 2 = ν y * (ν y * μ (x - y) ^ 2)).le)
    simpa only [countingConvolution, hmass, one_mul] using h
  rw [countingConvolution_comm μ ν]
  calc
    _ ≤ ∑ x : E, ∑ y : E, ν y * μ (x - y) ^ 2 := Finset.sum_le_sum (fun x _ => hpoint x)
    _ = ∑ y : E, ν y * ∑ x : E, μ (x - y) ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp only [sum_sub_right (fun x => μ x ^ 2), ← Finset.sum_mul, hmass, one_mul]

/-- Young's L1-L2 inequality in counting squared-norm form. The averaging
weight need not have total mass one. -/
theorem countingConvolution_squared_norm_le_mass {E : Type*} [AddCommGroup E] [Fintype E]
    (μ ν : E → ℝ) (hν : ∀ x, 0 ≤ ν x) :
    ∑ x : E, countingConvolution μ ν x ^ 2 ≤
      (∑ x : E, ν x) ^ 2 * ∑ x : E, μ x ^ 2 := by
  have hs : 0 ≤ ∑ x : E, ν x := Finset.sum_nonneg (fun x _ => hν x)
  have hpoint (x : E) : countingConvolution ν μ x ^ 2 ≤
      (∑ y : E, ν y) * ∑ y : E, ν y * μ (x - y) ^ 2 := by
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset E)
      (fun y _ => hν y) (fun y _ => mul_nonneg (hν y) (sq_nonneg (μ (x - y))))
      (fun y _ => (by ring : (ν y * μ (x - y)) ^ 2 = ν y * (ν y * μ (x - y) ^ 2)).le)
  rw [countingConvolution_comm μ ν]
  calc
    _ ≤ ∑ x : E, (∑ y : E, ν y) * ∑ y : E, ν y * μ (x - y) ^ 2 :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = (∑ y : E, ν y) * ∑ y : E, ν y * ∑ x : E, μ (x - y) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [sum_sub_right (fun x => μ x ^ 2), ← Finset.sum_mul]
      ring

end BinaryAdjacencyRank
