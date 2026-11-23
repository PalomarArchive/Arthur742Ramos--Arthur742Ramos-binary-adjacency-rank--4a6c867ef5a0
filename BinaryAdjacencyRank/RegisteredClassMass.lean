module
public import BinaryAdjacencyRank.JointPivotProbability
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- A class fixing every affine combination in a k-dimensional
registered coefficient space has product-law mass at most p^k. -/
theorem registered_linear_class_mass_bound (m : ℕ) {Ω E : Type*}
    [Fintype Ω] [DecidableEq Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (p : ℝ) (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p)
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (S : Finset (Fin m → Ω)) (g : (Fin m → ZMod 2) → E)
    (hregistered : ∀ ω ∈ S, ∀ c ∈ K, (∑ j, c j • f j (ω j)) = g c) :
    (∑ ω ∈ S, ∏ j, μ j (ω j)) ≤ p ^ Module.finrank (ZMod 2) K := by
  classical
  let k := Module.finrank (ZMod 2) K
  let b := Module.finBasis (ZMod 2) K
  let M : Matrix (Fin k) (Fin m) (ZMod 2) := fun i j => (b i).val j
  have hr : LinearIndependent (ZMod 2) M.row := by
    exact b.linearIndependent.map' K.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hh := joint_binary_linear_equations_probability k m μ hμ hmass f p hbound M hr
    (fun i => g (b i).val)
  let event : (Fin m → Ω) → Prop := fun ω => ∀ i : Fin k,
    (∑ j, M i j • f j (ω j)) = g (b i).val
  have hS (ω : Fin m → Ω) (hω : ω ∈ S) : event ω := by
    intro i
    exact hregistered ω hω (b i).val (b i).property
  calc
    _ = ∑ ω ∈ S, if event ω then ∏ j, μ j (ω j) else 0 := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [if_pos (hS ω hω)]
    _ ≤ ∑ ω : Fin m → Ω, if event ω then ∏ j, μ j (ω j) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      intro ω _ _
      split_ifs
      · exact Finset.prod_nonneg (fun j _ => hμ j (ω j))
      · rfl
    _ ≤ _ := hh
end BinaryAdjacencyRank
