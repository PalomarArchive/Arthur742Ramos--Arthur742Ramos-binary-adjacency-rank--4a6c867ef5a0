module
public import BinaryAdjacencyRank.FiniteIndependentHoeffding
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact physical probability of specified independent coordinate images,
retaining all repetitions in the physical sample maps. -/
theorem finite_product_coordinate_atoms {I Ω A : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq A]
    (μ : I → Ω → ℝ) (f : I → Ω → A) (a : I → A) :
    (∑ ω : I → Ω, if ∀ i, f i (ω i) = a i then ∏ i, μ i (ω i) else 0) =
      ∏ i, ∑ x : Ω, if f i x = a i then μ i x else 0 := by
  classical
  calc
    _ = ∑ ω : I → Ω, ∏ i, if f i (ω i) = a i then μ i (ω i) else 0 := by
      apply Finset.sum_congr rfl
      intro ω _
      simp only [Fintype.prod_ite_zero]
    _ = _ := (Fintype.prod_sum (fun i (x : Ω) => if f i x = a i then μ i x else 0)).symm

/-- Independent physical coordinate atoms cost the product of their
individual atom bounds. -/
theorem finite_product_coordinate_atom_bound {I Ω A : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq A]
    (μ : I → Ω → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (f : I → Ω → A)
    (p : I → ℝ) (hbound : ∀ i a, (∑ x : Ω, if f i x = a then μ i x else 0) ≤ p i)
    (a : I → A) :
    (∑ ω : I → Ω, if ∀ i, f i (ω i) = a i then ∏ i, μ i (ω i) else 0) ≤ ∏ i, p i := by
  rw [finite_product_coordinate_atoms]
  apply Finset.prod_le_prod₀
  · intro i _
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact hμ i x
    · rfl
  · intro i _
    exact hbound i (a i)
end BinaryAdjacencyRank
