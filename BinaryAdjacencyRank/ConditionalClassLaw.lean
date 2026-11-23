module
public import BinaryAdjacencyRank.ConditionalProductMarginal
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Conditioning a reference packet on a class with constant completion
probability recovers exactly its original product law restricted to that
class. No further density-comparison loss occurs inside the class. -/
theorem constant_completion_class_law {Ω : Type*} [DecidableEq Ω]
    (T : Finset Ω) (μ p : Ω → ℝ) (c Z : ℝ)
    (hc : 0 < c) (hZ : 0 < Z) (hT : 0 < ∑ ω ∈ T, μ ω)
    (hp : ∀ ω ∈ T, p ω = c) :
    0 < ∑ ω ∈ T, μ ω*p ω/Z ∧
      ∀ ω, (if ω ∈ T then (μ ω*p ω/Z)/(∑ η ∈ T, μ η*p η/Z) else 0) =
        if ω ∈ T then μ ω/(∑ η ∈ T, μ η) else 0 := by
  have hsum : (∑ ω ∈ T, μ ω*p ω/Z) = (c/Z)*(∑ ω ∈ T, μ ω) := by
    calc
      _ = ∑ ω ∈ T, (c/Z)*μ ω := Finset.sum_congr rfl (fun ω hω => by rw [hp ω hω]; ring)
      _ = _ := (Finset.mul_sum ..).symm
  refine ⟨?_,?_⟩
  · rw [hsum]
    exact mul_pos (div_pos hc hZ) hT
  · intro ω
    by_cases hω : ω ∈ T
    · simp only [if_pos hω,hp ω hω,hsum]
      field_simp
    · simp only [if_neg hω]

/-- A physical tuple class with constant original atom mass has exactly
the uniform class law after normalization. -/
theorem normalized_constant_class_law {Ω : Type*} [DecidableEq Ω]
    (T : Finset Ω) (μ : Ω → ℝ) (c : ℝ) (hc : 0 < c)
    (hconst : ∀ ω ∈ T, μ ω = c) :
    ∀ ω, (if ω ∈ T then μ ω/(∑ η ∈ T, μ η) else 0) =
      if ω ∈ T then 1/(T.card : ℝ) else 0 := by
  have hsum : (∑ ω ∈ T, μ ω) = (T.card : ℝ)*c := by
    simp only [Finset.sum_congr rfl hconst,Finset.sum_const,nsmul_eq_mul]
  intro ω
  by_cases hω : ω ∈ T
  · simp only [if_pos hω,hconst ω hω,hsum]
    have hT : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨ω,hω⟩)
    field_simp
  · simp only [if_neg hω]
end BinaryAdjacencyRank
