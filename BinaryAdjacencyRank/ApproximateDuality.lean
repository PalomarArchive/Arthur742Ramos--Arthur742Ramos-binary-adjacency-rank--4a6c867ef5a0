module

public import BinaryAdjacencyRank.ApproximateDualityIteration
public import BinaryAdjacencyRank.DualityLosses

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Uniform finite quantitative approximate duality for an absolute spectrum.
Any growth parameter K and stage t with K^t larger than the ambient space give
a nonempty constant rectangle. All losses depend only on ε,n,K,t, with the
full geometric exponent displayed, rather than on the chosen stopping stage. -/
theorem approximate_duality_absolute_spectrum {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (n : ℕ) (hambient : Fintype.card E ≤ 2 ^ n)
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hspec : ∀ a ∈ A, ε * Y.card ≤ |∑ y ∈ Y, binarySign (B a y)|)
    (K : ℝ) (hK : 0 < K) (t : ℕ) (hpower : (Fintype.card E : ℝ) < K ^ t) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold ε t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       (1 / (128 * Q * R ^ (12 : ℕ))) *
         ((ε / 2) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t) * A.card ≤ (A'.card : ℝ)) ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold ε t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       dualityBiasThreshold ε t ^ 2 * Y.card / (4 * R ^ (12 : ℕ)) ≤
         (2 ^ t : ℝ) * Y'.card) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c := by
  obtain ⟨i, A', Y', hi, hAA, hYY, hA', hY', hrow, hcol, c, hc⟩ :=
    approximate_duality_from_absolute_spectrum B A Y hA hY n hambient ε hε₀ hspec K hK t hpower
  let Q := ((n + 1 : ℝ) / dualityBiasThreshold ε t) ^ 2 * K
  let R : ℝ := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
  let Qᵢ := ((n + 1 : ℝ) / dualityBiasThreshold ε (i + 1)) ^ 2 * K
  let Rᵢ : ℝ := 2 ^ (14 : ℕ) * Qᵢ ^ (6 : ℕ)
  have hτt := dualityBiasThreshold_pos ε hε₀ t
  have hτi := dualityBiasThreshold_pos ε hε₀ i
  have hτi₁ := dualityBiasThreshold_pos ε hε₀ (i + 1)
  have hanti := dualityBiasThreshold_antitone ε hε₀.le hε₁
  have hτle : dualityBiasThreshold ε t ≤ dualityBiasThreshold ε (i + 1) := hanti hi
  have hτle' : dualityBiasThreshold ε t ≤ dualityBiasThreshold ε i := hanti hi.le
  have hQpos : 0 < Q := mul_pos (sq_pos_of_pos (div_pos (by positivity) hτt)) hK
  have hQᵢpos : 0 < Qᵢ := mul_pos (sq_pos_of_pos (div_pos (by positivity) hτi₁)) hK
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hRᵢpos : 0 < Rᵢ := by dsimp [Rᵢ]; positivity
  have hquot : (n + 1 : ℝ) / dualityBiasThreshold ε (i + 1) ≤
      (n + 1 : ℝ) / dualityBiasThreshold ε t :=
    div_le_div_of_nonneg_left (by positivity) hτt hτle
  have hQle : Qᵢ ≤ Q := by
    dsimp [Qᵢ, Q]
    gcongr
  have hRle : Rᵢ ≤ R := by dsimp [Rᵢ, R]; gcongr
  refine ⟨A', Y', hAA, hYY, hA', hY', ?_, ?_, c, hc⟩
  · change (1 / (128 * Q * R ^ (12 : ℕ))) *
        ((ε / 2) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t) * A.card ≤ (A'.card : ℝ)
    change (1 / (128 * Qᵢ * Rᵢ ^ (12 : ℕ))) *
        (∏ k ∈ Finset.range i, dualityBiasThreshold ε (k + 1) / (2 * (n + 1))) *
        A.card ≤ (A'.card : ℝ) at hrow
    have hcoef : 1 / (128 * Q * R ^ (12 : ℕ)) ≤ 1 / (128 * Qᵢ * Rᵢ ^ (12 : ℕ)) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hprod := duality_loss_product_lower ε hε₀ hε₁ n i t hi.le
    have hmul := mul_le_mul hcoef hprod (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg A.card)).trans hrow
  · change dualityBiasThreshold ε t ^ 2 * Y.card / (4 * R ^ (12 : ℕ)) ≤
        (2 ^ t : ℝ) * Y'.card
    change dualityBiasThreshold ε i ^ 2 * Y.card / (4 * Rᵢ ^ (12 : ℕ)) ≤
        (2 ^ i : ℝ) * Y'.card at hcol
    have hleft : dualityBiasThreshold ε t ^ 2 * Y.card / (4 * R ^ (12 : ℕ)) ≤
        dualityBiasThreshold ε i ^ 2 * Y.card / (4 * Rᵢ ^ (12 : ℕ)) := by
      apply div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · gcongr
      · gcongr
    have hright : (2 ^ i : ℝ) * Y'.card ≤ (2 ^ t : ℝ) * Y'.card := by
      gcongr
      norm_num
    exact hleft.trans (hcol.trans hright)

end BinaryAdjacencyRank
