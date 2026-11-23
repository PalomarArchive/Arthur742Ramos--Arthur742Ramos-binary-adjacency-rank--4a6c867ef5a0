module
public import BinaryAdjacencyRank.ProductAtoms
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Freezing nonpivot coordinates fixes at most one vector of pivot
images, so the constrained physical mass costs the product atom bound. -/
theorem independent_pivot_constraint_bound {P Q Ω A : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    [Fintype Ω] [DecidableEq A] [Nonempty A]
    (μ : P → Ω → ℝ) (ν : Q → Ω → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ j x, 0 ≤ ν j x)
    (hmass : ∀ j, (∑ x, ν j x) = 1)
    (f : P → Ω → A) (p : P → ℝ)
    (hbound : ∀ i a, (∑ x : Ω, if f i x = a then μ i x else 0) ≤ p i)
    (C : (P → A) → (Q → Ω) → Prop) [DecidablePred (Function.uncurry C)]
    (hunique : ∀ η a b, C a η → C b η → a = b) :
    (∑ η : Q → Ω, (∏ j, ν j (η j)) *
      (∑ ω : P → Ω, if C (fun i => f i (ω i)) η then ∏ i, μ i (ω i) else 0)) ≤ ∏ i, p i := by
  classical
  have hp₀ (i : P) : 0 ≤ p i :=
    (Finset.sum_nonneg (fun x _ => by split_ifs; exact hμ i x; rfl)).trans
      (hbound i (Classical.choice inferInstance))
  have hprod₀ : 0 ≤ ∏ i, p i := Finset.prod_nonneg (fun i _ => hp₀ i)
  have hcond (η : Q → Ω) :
      (∑ ω : P → Ω, if C (fun i => f i (ω i)) η then ∏ i, μ i (ω i) else 0) ≤ ∏ i, p i := by
    by_cases hex : ∃ a, C a η
    · obtain ⟨a, ha⟩ := hex
      have hiff (ω : P → Ω) : C (fun i => f i (ω i)) η ↔ ∀ i, f i (ω i) = a i := by
        constructor
        · intro h i
          exact congrFun (hunique η _ a h ha) i
        · intro h
          have heq : (fun i => f i (ω i)) = a := funext h
          rw [heq]
          exact ha
      simp only [hiff]
      exact finite_product_coordinate_atom_bound μ hμ f p hbound a
    · have hnone (ω : P → Ω) : ¬C (fun i => f i (ω i)) η := fun h => hex ⟨_, h⟩
      simpa only [hnone, ite_false, Finset.sum_const_zero] using hprod₀
  calc
    _ ≤ ∑ η : Q → Ω, (∏ j, ν j (η j)) * ∏ i, p i := Finset.sum_le_sum
      (fun η _ => mul_le_mul_of_nonneg_left (hcond η) (Finset.prod_nonneg (fun j _ => hν j (η j))))
    _ = (∑ η : Q → Ω, ∏ j, ν j (η j)) * ∏ i, p i := (Finset.sum_mul _ _ _).symm
    _ = ∏ i, p i := by rw [finite_independent_mass ν hmass, one_mul]
end BinaryAdjacencyRank
