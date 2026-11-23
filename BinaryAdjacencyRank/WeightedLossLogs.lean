module

public import BinaryAdjacencyRank.WeightedFlattening

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The explicit weighted concentration losses have logarithms bounded by
an absolute constant plus a constant times log K. Conservative constants
avoid any numerical approximation of logarithms. -/
theorem weighted_loss_logs (K : ℝ) (hK : 1 ≤ K) :
    let t := 100 * K
    let Q := 10 * K * t ^ 7
    let R := (2 : ℝ) ^ 14 * Q ^ 6
    let C := 4 * R ^ 12 * t
    let D := 320 * K * Q * R ^ 12 * t ^ 3
    (0 ≤ Real.log C ∧ Real.log C ≤ 60000 + 600 * Real.log K) ∧
      (0 ≤ Real.log D ∧ Real.log D ≤ 60000 + 600 * Real.log K) := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hk : 0 ≤ Real.log K := Real.log_nonneg hK
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have h10 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  have h100 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
  have h320 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 320)
  have l2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have l4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have l10 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)
  have l100 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 100)
  have l320 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 320)
  dsimp only
  simp (disch := positivity) only [Real.log_mul, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;> constructor <;> linarith only [hk, h2, h4, h10, h100, h320, l2, l4, l10, l100, l320]

/-- A convenient absolute-constant form of weighted flattening. -/
theorem weighted_flattening_absolute_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b : ℝ) (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hb : 0 ≤ b)
    (hcoset : ∀ H : Submodule (ZMod 2) E,
      (∑ x : E, if x ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (K : ℝ) (hK : 1 ≤ K)
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    lam * Real.log ((Fintype.card E : ℝ) * ∑ x : E, μ x ^ 2) ≤
      b + 120000 * (1 + Real.log K) := by
  let t := 100 * K
  let Q := 10 * K * t ^ 7
  let R := (2 : ℝ) ^ 14 * Q ^ 6
  let C := 4 * R ^ 12 * t
  let D := 320 * K * Q * R ^ 12 * t ^ 3
  have h := weighted_flattening_log_bound μ hμ hmass lam b hlam hcoset K hK hlarge
  obtain ⟨⟨hC₀, hC⟩, ⟨hD₀, hD⟩⟩ := weighted_loss_logs K hK
  have hk : 0 ≤ Real.log K := Real.log_nonneg hK
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hhC : lam * Real.log C ≤ Real.log C := by nlinarith only [hlam₁, hC₀]
  have hhD : Real.log 2 * (b + Real.log D) ≤ b + Real.log D := by
    nlinarith only [h2, hb, hD₀]
  change lam * Real.log ((Fintype.card E : ℝ) * ∑ x : E, μ x ^ 2) ≤
    Real.log 2 * (b + Real.log D) + lam * Real.log C at h
  change Real.log C ≤ _ at hC
  change Real.log D ≤ _ at hD
  linarith only [h, hC, hD, hhC, hhD, hk]

end BinaryAdjacencyRank
