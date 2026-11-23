module
public import BinaryAdjacencyRank.GenericPacket
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Forgetting a finite auxiliary coordinate costs at most its cardinality
in an upper atom bound, including the two affine constant bits. -/
theorem finite_marginal_atom_bound {Ω A B : Type*} [Fintype Ω] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (μ : Ω → ℝ) (f : Ω → A) (g : Ω → B) (p : ℝ)
    (h : ∀ a b, (∑ x, if (f x, g x) = (a, b) then μ x else 0) ≤ p) (a : A) :
    (∑ x, if f x = a then μ x else 0) ≤ (Fintype.card B : ℝ) * p := by
  classical
  let T := Finset.univ.image (fun b : B => (a, b))
  have hcard : T.card = Fintype.card B := by
    rw [Finset.card_image_of_injective _ (fun b b' h => congrArg Prod.snd h), Finset.card_univ]
  have hmem (x : Ω) : (f x, g x) ∈ T ↔ f x = a := by
    constructor
    · intro hx
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx
      exact (congrArg Prod.fst hb).symm
    · intro hx
      apply Finset.mem_image.mpr
      exact ⟨g x, Finset.mem_univ _, Prod.ext hx.symm rfl⟩
  have hh := finite_image_event_mass_bound μ (fun x => (f x, g x)) T p
    (by intro b; exact h b.1 b.2)
  simpa only [hmem, hcard] using hh

/-- Conditioning a physical product law on a class costs at most the
reciprocal of its mass for every exceptional event. -/
theorem finite_conditional_event_mass_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (S : Finset Ω)
    (P : Ω → Prop) [DecidablePred P]
    (B ρ : ℝ) (hρ : 0 < ρ) (hS : ρ ≤ ∑ x ∈ S, μ x)
    (hP : (∑ x : Ω, if P x then μ x else 0) ≤ B) :
    (∑ x ∈ S, if P x then μ x else 0) / (∑ x ∈ S, μ x) ≤ B / ρ := by
  have hnum : (∑ x ∈ S, if P x then μ x else 0) ≤ ∑ x : Ω, if P x then μ x else 0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    intro x _ _
    split_ifs
    · exact hμ x
    · rfl
  have hB : 0 ≤ B := (Finset.sum_nonneg (fun x _ => by split_ifs; exact hμ x; rfl)).trans hP
  have hm : 0 < ∑ x ∈ S, μ x := hρ.trans_le hS
  exact (div_le_div_of_nonneg_right (hnum.trans hP) hm.le).trans
    (div_le_div_of_nonneg_left hB hρ hS)

/-- The conditional large-dimension tail has the exact exponential form
exp(A-B), without an implicit probability comparison hypothesis. -/
theorem finite_conditional_exponential_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (S : Finset Ω)
    (P : Ω → Prop) [DecidablePred P] (A B : ℝ)
    (hS : Real.exp (-A) ≤ ∑ x ∈ S, μ x)
    (hP : (∑ x : Ω, if P x then μ x else 0) ≤ Real.exp (-B)) :
    (∑ x ∈ S, if P x then μ x else 0) / (∑ x ∈ S, μ x) ≤ Real.exp (A - B) := by
  have hh := finite_conditional_event_mass_bound μ hμ S P (Real.exp (-B)) (Real.exp (-A))
    (Real.exp_pos _) hS hP
  have heq : Real.exp (-B) / Real.exp (-A) = Real.exp (A - B) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  exact hh.trans_eq heq
end BinaryAdjacencyRank
