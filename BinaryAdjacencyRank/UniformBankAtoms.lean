module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A uniform physical bank is a normalized finite probability law. -/
theorem uniform_bank_mass {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Finset Ω) (hB : B.Nonempty) :
    (∑ x : Ω, if x ∈ B then (1 / (B.card : ℝ)) else 0) = 1 := by
  have hcard : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
  rw [← Finset.sum_filter]
  simp [hcard]

/-- Exact physical atom probability in a bank, counting repeated images. -/
theorem uniform_bank_image_atom {Ω A : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq A]
    (B : Finset Ω) (f : Ω → A) (a : A) :
    (∑ x : Ω, if f x = a then (if x ∈ B then (1 / (B.card : ℝ)) else 0) else 0) =
      ((B.filter (fun x => f x = a)).card : ℝ) / B.card := by
  classical
  have ht (x : Ω) :
      (if f x = a then (if x ∈ B then (1 / (B.card : ℝ)) else 0) else 0) =
      (if x ∈ B ∧ f x = a then (1 / (B.card : ℝ)) else 0) := by
    by_cases hf : f x = a <;> by_cases hx : x ∈ B <;> simp [hf, hx]
  simp_rw [ht]
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun x => x ∈ B ∧ f x = a) = B.filter (fun x => f x = a) := by
    ext x
    simp
  rw [hs, Finset.sum_const]
  simp [div_eq_mul_inv]

/-- Restricting a physical bank preserves any uniform bound on the
number of vertices with a prescribed image. -/
theorem uniform_bank_atom_bound {Ω A : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq A]
    (X B : Finset Ω) (hBX : B ⊆ X) (f : Ω → A) (K : ℕ)
    (hcount : ∀ a, (X.filter (fun x => f x = a)).card ≤ K) (a : A) :
    (∑ x : Ω, if f x = a then (if x ∈ B then (1 / (B.card : ℝ)) else 0) else 0) ≤
      (K : ℝ) / B.card := by
  rw [uniform_bank_image_atom]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ hBX)).trans (hcount a)

/-- An atom bound for a component also bounds every joint image atom. -/
theorem finite_joint_atom_bound_of_component {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : Ω → A) (g : Ω → B) (p : ℝ)
    (hf : ∀ a, (∑ x, if f x = a then μ x else 0) ≤ p) (a : A) (b : B) :
    (∑ x, if (f x, g x) = (a, b) then μ x else 0) ≤ p := by
  apply le_trans _ (hf a)
  apply Finset.sum_le_sum
  intro x _
  by_cases h : (f x, g x) = (a, b)
  · have hf : f x = a := congrArg Prod.fst h
    rw [if_pos h, if_pos hf]
  · simp only [h, ite_false]
    split_ifs
    · exact hμ x
    · rfl
end BinaryAdjacencyRank
