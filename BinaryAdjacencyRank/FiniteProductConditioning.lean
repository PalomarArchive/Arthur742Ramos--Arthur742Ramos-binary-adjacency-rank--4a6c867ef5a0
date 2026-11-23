module
public import BinaryAdjacencyRank.FiniteIndependentHoeffding
public import Mathlib.Logic.Equiv.Prod
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact finite Fubini formula for freezing a block of independent
physical positions before testing an arbitrary packet event. -/
theorem finite_product_split_event {P Q Ω : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype Ω]
    (μ : P → Ω → ℝ) (ν : Q → Ω → ℝ)
    (E : ((P ⊕ Q) → Ω) → Prop) [DecidablePred E] :
    (∑ ω : (P ⊕ Q) → Ω,
      if E ω then ∏ i : P ⊕ Q, Sum.elim μ ν i (ω i) else 0) =
    ∑ η : Q → Ω, (∏ j, ν j (η j)) *
      (∑ ω : P → Ω, if E (Sum.elim ω η) then ∏ i, μ i (ω i) else 0) := by
  classical
  let e := Equiv.sumArrowEquivProdArrow P Q Ω
  rw [← e.symm.sum_comp (fun ω : (P ⊕ Q) → Ω =>
    if E ω then ∏ i : P ⊕ Q, Sum.elim μ ν i (ω i) else 0)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  change (if E (Sum.elim ω η) then ∏ i : P ⊕ Q, Sum.elim μ ν i (Sum.elim ω η i) else 0) = _
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> ring
end BinaryAdjacencyRank
