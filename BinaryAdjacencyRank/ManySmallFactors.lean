module

public import BinaryAdjacencyRank.FourierMomentMonotonicity

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A product with at least m small factors is at most δ^m when every
remaining factor has absolute value at most one. -/
theorem abs_prod_le_pow_of_many_small {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (S : Finset I) (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (ha : ∀ i, |a i| ≤ 1) (hsmall : ∀ i ∈ S, |a i| ≤ δ)
    (m : ℕ) (hm : m ≤ S.card) : |∏ i, a i| ≤ δ ^ m := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i : I, if i ∈ S then δ else 1 := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i hi
      split_ifs with h
      · exact hsmall i h
      · exact ha i
    _ = δ ^ S.card := by rw [Fintype.prod_ite_mem]; simp
    _ ≤ _ := pow_le_pow_of_le_one hδ hδ₁ hm

end BinaryAdjacencyRank
