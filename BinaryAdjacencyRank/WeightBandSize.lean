module

public import BinaryAdjacencyRank.WeightBandEnergy

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A nonnegative weight bounded by U on a support has squared norm at
most U² times that support's cardinality. -/
theorem restricted_squared_norm_le_card {E : Type*} [Fintype E]
    (μ : E → ℝ) (S : Finset E) (U : ℝ) (hμ : ∀ x, 0 ≤ μ x) (hU : 0 ≤ U)
    (hupper : ∀ x ∈ S, μ x ≤ U) :
    (∑ x : E, (if x ∈ S then μ x else 0) ^ 2) ≤ U ^ 2 * (S.card : ℝ) := by
  calc
    _ = ∑ x ∈ S, μ x ^ 2 := by simp [ite_pow, Finset.sum_ite]
    _ ≤ ∑ _x ∈ S, U ^ 2 := Finset.sum_le_sum (fun x hx => pow_le_pow_left₀ (hμ x) (hupper x hx) 2)
    _ = _ := by simp [mul_comm]

/-- The energy retained by the middle band forces its cardinality to be
large relative to the inverse original squared norm. -/
theorem weight_band_card_lower {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) (S : Finset E) (A t K : ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hmass : ∑ x, μ x = 1) (hA : 0 < A) (ht : 0 < t) (hK : 0 < K)
    (hupper : ∀ x ∈ S, μ x ≤ A * t)
    (henergy : A / (10 * K) ≤ ∑ x : E,
      countingConvolution (fun y => if y ∈ S then μ y else 0)
        (fun y => if y ∈ S then μ y else 0) x ^ 2) :
    1 / (10 * K * A * t ^ 2) ≤ (S.card : ℝ) := by
  let β := fun x => if x ∈ S then μ x else 0
  have hβ (x : E) : 0 ≤ β x := by dsimp [β]; split_ifs <;> first | exact hμ x | exact le_rfl
  have hmassβ : ∑ x, β x ≤ 1 := restricted_weight_mass_le_one μ hμ hmass (fun x => x ∈ S)
  have hyoung := countingConvolution_squared_norm_le_subprobability β β hβ hmassβ
  have hnorm := restricted_squared_norm_le_card μ S (A * t) hμ (mul_nonneg hA.le ht.le) hupper
  have hlow : A / (10 * K) ≤ (A * t) ^ 2 * S.card := henergy.trans (hyoung.trans hnorm)
  apply (div_le_iff₀ (by positivity : 0 < 10 * K * A * t ^ 2)).mpr
  have hh := (div_le_iff₀ (by positivity : 0 < 10 * K)).mp hlow
  apply (mul_le_mul_iff_of_pos_left hA).mp
  calc
    A * 1 = A := mul_one _
    _ ≤ _ := hh
    _ = _ := by ring

end BinaryAdjacencyRank
