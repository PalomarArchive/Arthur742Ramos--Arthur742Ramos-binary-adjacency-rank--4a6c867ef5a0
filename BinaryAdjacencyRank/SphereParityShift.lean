module
public import BinaryAdjacencyRank.SphereParity
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Pairing a test character with the sphere parity character leaves its
weighted expansion term unchanged on every parity-compatible affine coset. -/
theorem sphere_parity_shifted_character_pair {I : Type*} [Fintype I] [DecidableEq I]
    (μ : (I → ZMod 2) → ℝ) (k : ℕ)
    (hsupport : ∀ x, μ x ≠ 0 → (Finset.univ.filter (fun i => x i = 1)).card = k)
    (ξ θ : Module.Dual (ZMod 2) (I → ZMod 2)) (hξ : ∀ x, ξ x = ∑ i, x i)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2)) :
    binarySign (ξ u) * (∑ x, μ x * binarySign ((θ+ξ) x)) =
      ∑ x, μ x * binarySign (θ x) := by
  have huξ : ξ u = (k : ZMod 2) := by rw [hξ,hu]
  have hsign : binarySign (k : ZMod 2) * binarySign (k : ZMod 2) = 1 := by
    rw [← binarySign_add,ZModModule.add_self]
    rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hz : μ x = 0
  · simp only [hz,zero_mul,mul_zero]
  · have hxξ : ξ x = (k : ZMod 2) := by rw [hξ,binary_word_sum_eq_support_card,hsupport x hz]
    rw [huξ,LinearMap.add_apply,binarySign_add,hxξ]
    calc
      _ = (μ x * binarySign (θ x)) * (binarySign (k : ZMod 2) * binarySign (k : ZMod 2)) := by ring
      _ = _ := by rw [hsign,mul_one]
end BinaryAdjacencyRank
