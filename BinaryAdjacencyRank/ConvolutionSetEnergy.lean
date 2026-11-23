module

public import BinaryAdjacencyRank.CountingConvolution

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A counting convolution is the weighted sum over all ordered sum
representations in a finite support. -/
theorem countingConvolution_eq_support_pairs {E : Type*} [AddCommGroup E] [Fintype E]
    (μ ν : E → ℝ) (S T : Finset E) (hμ : ∀ x ∉ S, μ x = 0) (hν : ∀ x ∉ T, ν x = 0) (x : E) :
    countingConvolution μ ν x =
      ∑ p ∈ (S ×ˢ T).filter (fun yz => yz.1 + yz.2 = x), μ p.1 * ν p.2 := by
  have hcond (y z : E) : y + z = x ↔ z = x - y := by
    constructor
    · intro h
      exact (eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using h)
    · intro h
      rw [h]
      abel
  have hinner (y : E) : (∑ z ∈ T, if y + z = x then μ y * ν z else 0) = μ y * ν (x - y) := by
    simp only [hcond, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [hν _ h, mul_zero]
  rw [Finset.sum_filter, Finset.sum_product]
  simp only [hinner]
  apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
  intro y hy hnot
  rw [hμ y hnot, zero_mul]

/-- A bounded nonnegative weight supported on S has its convolution
squared norm bounded by U⁴ times the raw counting energy of S. -/
theorem countingConvolution_squared_norm_le_set_energy {E : Type*}
    [AddCommGroup E] [Fintype E] (μ : E → ℝ) (S : Finset E) (U : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hU : 0 ≤ U) (hupper : ∀ x ∈ S, μ x ≤ U)
    (hsupport : ∀ x ∉ S, μ x = 0) :
    (∑ x : E, countingConvolution μ μ x ^ 2) ≤
      U ^ 4 * ∑ x : E, (((S ×ˢ S).filter (fun yz => yz.1 + yz.2 = x)).card : ℝ) ^ 2 := by
  have hpoint (x : E) : countingConvolution μ μ x ≤
      U ^ 2 * (((S ×ˢ S).filter (fun yz => yz.1 + yz.2 = x)).card : ℝ) := by
    rw [countingConvolution_eq_support_pairs μ μ S S hsupport hsupport]
    calc
      _ ≤ ∑ _p ∈ (S ×ˢ S).filter (fun yz => yz.1 + yz.2 = x), U ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        simpa only [pow_two] using mul_le_mul (hupper p.1 hm.1) (hupper p.2 hm.2) (hμ _) hU
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ ∑ x : E, (U ^ 2 * (((S ×ˢ S).filter (fun yz => yz.1 + yz.2 = x)).card : ℝ)) ^ 2 :=
      Finset.sum_le_sum (fun x _ => pow_le_pow_left₀ (countingConvolution_nonneg μ μ hμ hμ x) (hpoint x) 2)
    _ = _ := by simp only [mul_pow, ← pow_mul, ← Finset.mul_sum]

end BinaryAdjacencyRank
