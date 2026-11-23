module
public import BinaryAdjacencyRank.FiniteProductConditioning
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Coordinatewise constraints factor exactly under a finite independent
law, including constraints on an entire paired coordinate. -/
theorem finite_independent_coordinate_events {I A : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] (μ : I → A → ℝ) (P : I → A → Prop)
    [∀ i, DecidablePred (P i)] :
    (∑ x : I → A, if ∀ i, P i (x i) then ∏ i, μ i (x i) else 0) =
      ∏ i, ∑ a : A, if P i a then μ i a else 0 := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, P i (x i)
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg hi

/-- The probability of all independently sampled coordinate pairs agreeing
is the collision probability raised to the number of pairs. -/
theorem independent_pairs_agreement_mass {J A : Type*}
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] (μ : A → ℝ) :
    (∑ x : J → A × A, if ∀ j, (x j).1 = (x j).2 then
      ∏ j, μ (x j).1 * μ (x j).2 else 0) =
      (∑ a : A, μ a ^ 2) ^ Fintype.card J := by
  have he := finite_independent_coordinate_events
    (fun _j : J => fun ab : A × A => μ ab.1 * μ ab.2)
    (fun _j : J => fun ab : A × A => ab.1 = ab.2)
  rw [he]
  have hh : (∑ ab : A × A, if ab.1 = ab.2 then μ ab.1 * μ ab.2 else 0) = ∑ a : A, μ a ^ 2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp [pow_two]
  simp only [hh, Finset.prod_const, Finset.card_univ]
end BinaryAdjacencyRank
