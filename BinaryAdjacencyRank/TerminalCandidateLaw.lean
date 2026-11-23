module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Restriction to a positive-mass terminal class defines a probability law. -/
theorem terminal_candidate_law {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (T : Finset Ω)
    (hT : 0 < ∑ x ∈ T, μ x) :
    (∀ x, 0 ≤ (if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0)) ∧
    (∑ x : Ω, if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0) = 1 := by
  constructor
  · intro x
    split_ifs
    · exact div_nonneg (hμ x) hT.le
    · rfl
  · rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.sum_div, div_self hT.ne']

/-- A class-relative atom estimate becomes an unconditional atom estimate
in its normalized candidate law. -/
theorem terminal_candidate_atom {Ω A : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq A] (μ : Ω → ℝ) (T : Finset Ω) (f : Ω → A) (a : A) :
    (∑ x : Ω, if f x = a then
      (if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0) else 0) =
      (∑ x ∈ T, if f x = a then μ x else 0) / (∑ y ∈ T, μ y) := by
  classical
  have he (x : Ω) : (if f x = a then
      (if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0) else 0) =
      (if x ∈ T then (if f x = a then μ x else 0) / (∑ y ∈ T, μ y) else 0) := by
    by_cases hf : f x = a <;> by_cases hx : x ∈ T <;> simp [hf, hx]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact (Finset.sum_div ..).symm

/-- Flatness of every unregistered affine form survives normalization. -/
theorem terminal_candidate_atom_bound {Ω A : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq A] (μ : Ω → ℝ) (T : Finset Ω) (f : Ω → A) (p : ℝ)
    (hT : 0 < ∑ x ∈ T, μ x)
    (hf : ∀ a, (∑ x ∈ T, if f x = a then μ x else 0) ≤ p * (∑ x ∈ T, μ x)) (a : A) :
    (∑ x : Ω, if f x = a then
      (if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0) else 0) ≤ p := by
  rw [terminal_candidate_atom]
  exact (div_le_iff₀ hT).mpr (hf a)
/-- Exact event probabilities in the normalized terminal class. -/
theorem terminal_candidate_event {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (T : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    (∑ x : Ω, if P x then
      (if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0) else 0) =
      (∑ x ∈ T, if P x then μ x else 0) / (∑ y ∈ T, μ y) := by
  classical
  have he (x : Ω) : (if P x then
      (if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0) else 0) =
      (if x ∈ T then (if P x then μ x else 0) / (∑ y ∈ T, μ y) else 0) := by
    by_cases hp : P x <;> by_cases hx : x ∈ T <;> simp [hp, hx]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact (Finset.sum_div ..).symm
end BinaryAdjacencyRank
