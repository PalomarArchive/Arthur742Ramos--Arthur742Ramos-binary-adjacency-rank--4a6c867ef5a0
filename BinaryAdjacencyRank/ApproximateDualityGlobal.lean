module

public import BinaryAdjacencyRank.ApproximateDuality
public import BinaryAdjacencyRank.BiasSelection

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Quantitative approximate duality from global absolute bias, as required
by the manuscript. Initial row selection costs η/2 and halves the threshold;
the iteration and all remaining losses are explicit and unconditional. -/
theorem approximate_duality_global_bias {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (n : ℕ) (hambient : Fintype.card E ≤ 2 ^ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hbias : η * A.card * Y.card ≤ |∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y)|)
    (K : ℝ) (hK : 0 < K) (t : ℕ) (hpower : (Fintype.card E : ℝ) < K ^ t) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
         ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t) * A.card ≤ (A'.card : ℝ)) ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       dualityBiasThreshold (η / 2) t ^ 2 * Y.card / (4 * R ^ (12 : ℕ)) ≤
         (2 ^ t : ℝ) * Y'.card) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  obtain ⟨S, hSA, hS, hScard, hspec⟩ := exists_many_biased_rows B A Y hA hY η hη₀ hbias
  obtain ⟨A', Y', hAS, hYY, hA', hY', hrow, hcol, c, hc⟩ :=
    approximate_duality_absolute_spectrum B S Y hS hY n hambient (η / 2)
      (by positivity) (by linarith) hspec K hK t hpower
  refine ⟨A', Y', hAS.trans hSA, hYY, hA', hY', ?_, hcol, c, hc⟩
  let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
  let R : ℝ := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
  let P := (η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t
  have hQ : 0 < Q := mul_pos (sq_pos_of_pos (div_pos (by positivity)
    (dualityBiasThreshold_pos (η / 2) (by positivity) t))) hK
  have hR : 0 < R := by dsimp [R]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hcoef : 0 ≤ (1 / (128 * Q * R ^ (12 : ℕ))) * P := by positivity
  have heq : η / 2 / 2 = η / 4 := by ring
  simp only [heq] at hrow
  change (1 / (128 * Q * R ^ (12 : ℕ))) * P * S.card ≤ (A'.card : ℝ) at hrow
  change (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) * P * A.card ≤ (A'.card : ℝ)
  have hscale (α p a s a' : ℝ) (hc : 0 ≤ α * p) (hs : η / 2 * a ≤ s)
      (hr : α * p * s ≤ a') : (η / 2 * α) * p * a ≤ a' := by
    nlinarith only [mul_le_mul_of_nonneg_left hs hc, hr]
  exact hscale _ _ _ _ _ hcoef hScard hrow

end BinaryAdjacencyRank
