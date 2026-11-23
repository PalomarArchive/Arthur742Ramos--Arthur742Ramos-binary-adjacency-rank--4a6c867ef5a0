module

public import BinaryAdjacencyRank.DualityGrowth

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact product of all row-loss factors in the backwards iteration. The
geometric sum in the exponent is 2^(t+1)-2, rather than a linear function of t. -/
theorem duality_loss_product (ε : ℝ) (n t : ℕ) :
    (∏ k ∈ Finset.range t, dualityBiasThreshold ε (k + 1) / (2 * (n + 1))) =
      (ε / 2) ^ (2 ^ (t + 1) - 2) / (n + 1 : ℝ) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Finset.prod_range_succ, ih]
    have hfactor : dualityBiasThreshold ε (t + 1) / (2 * (n + 1)) =
        (ε / 2) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) := by
      unfold dualityBiasThreshold
      rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hfactor, div_mul_div_comm, ← pow_add, ← pow_succ]
    congr 2
    have hpow : 2 ≤ 2 ^ (t + 1) := by
      calc
        2 = 2 ^ (1 : ℕ) := by norm_num
        _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show t + 1 + 1 = (t + 1) + 1 from rfl, pow_succ]
    omega

/-- The explicit thresholds decrease while the initial bias is in the unit
interval. This permits every stopping-stage loss to be bounded using one
terminal stage. -/
theorem dualityBiasThreshold_antitone (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    Antitone (dualityBiasThreshold ε) := by
  apply antitone_nat_of_succ_le
  intro i
  have hbound := dualityBiasThreshold_bounds ε hε₀ hε₁ i
  rw [dualityBiasThreshold_succ]
  nlinarith [mul_nonneg hbound.1 (sub_nonneg.mpr hbound.2)]

/-- A uniform lower bound on the rollback product for every stage before t.
The expression retains the geometric exponent explicitly. -/
theorem duality_loss_product_lower (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (n i t : ℕ) (hit : i ≤ t) :
    (ε / 2) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t ≤
      ∏ k ∈ Finset.range i, dualityBiasThreshold ε (k + 1) / (2 * (n + 1)) := by
  rw [duality_loss_product]
  have he₀ : 0 ≤ ε / 2 := by positivity
  have he₁ : ε / 2 ≤ 1 := by linarith
  have hexp : 2 ^ (i + 1) - 2 ≤ 2 ^ (t + 1) :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hnum := pow_le_pow_of_le_one he₀ he₁ hexp
  have hden : (n + 1 : ℝ) ^ i ≤ (n + 1 : ℝ) ^ t :=
    pow_le_pow_right₀ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hit
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

end BinaryAdjacencyRank
