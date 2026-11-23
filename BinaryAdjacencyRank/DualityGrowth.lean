module

public import BinaryAdjacencyRank.StatementDefinitions

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A bounded sequence of nonempty set sizes cannot keep growing by K past
a stage at which K^t exceeds the ambient cardinality. -/
theorem exists_cardinality_growth_stop (a : ℕ → ℕ) (K : ℝ) (hK : 0 ≤ K)
    (M t : ℕ) (ha₀ : 0 < a 0) (hterminal : a t ≤ M) (hpower : (M : ℝ) < K ^ t) :
    ∃ i : ℕ, i < t ∧ (a (i + 1) : ℝ) ≤ K * a i := by
  by_contra h
  have hgrow : ∀ i < t, K * (a i : ℝ) < a (i + 1) := by
    intro i hi
    exact lt_of_not_ge (fun hh => h ⟨i, hi, hh⟩)
  have hlower : ∀ i ≤ t, K ^ i ≤ (a i : ℝ) := by
    intro i hi
    induction i with
    | zero => simpa using (show (1 : ℝ) ≤ a 0 by exact_mod_cast ha₀)
    | succ i ih =>
      have hprev := ih (Nat.le_of_succ_le hi)
      calc
        _ = K * K ^ i := by rw [pow_succ]; ring
        _ ≤ K * (a i : ℝ) := mul_le_mul_of_nonneg_left hprev hK
        _ ≤ _ := (hgrow i (Nat.lt_of_succ_le hi)).le
  have ht := hlower t le_rfl
  have hM : (a t : ℝ) ≤ M := by exact_mod_cast hterminal
  linarith

/-- Initial bias threshold. -/
theorem dualityBiasThreshold_zero (ε : ℝ) : dualityBiasThreshold ε 0 = ε := by
  norm_num [dualityBiasThreshold]; ring

/-- Exact squaring recurrence used by the approximate-duality iteration. -/
theorem dualityBiasThreshold_succ (ε : ℝ) (i : ℕ) :
    dualityBiasThreshold ε (i + 1) = dualityBiasThreshold ε i ^ 2 / 2 := by
  simp only [dualityBiasThreshold, pow_succ, pow_mul]
  ring

/-- Positive initial bias remains positive at every finite stage. -/
theorem dualityBiasThreshold_pos (ε : ℝ) (hε : 0 < ε) (i : ℕ) :
    0 < dualityBiasThreshold ε i := by
  unfold dualityBiasThreshold
  positivity

/-- Unit-range bias thresholds remain in the unit interval. -/
theorem dualityBiasThreshold_bounds (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (i : ℕ) :
    0 ≤ dualityBiasThreshold ε i ∧ dualityBiasThreshold ε i ≤ 1 := by
  induction i with
  | zero => simpa only [dualityBiasThreshold_zero] using And.intro hε₀ hε₁
  | succ i ih =>
    rw [dualityBiasThreshold_succ]
    constructor
    · positivity
    · nlinarith [sq_nonneg (dualityBiasThreshold ε i - 1)]

end BinaryAdjacencyRank
