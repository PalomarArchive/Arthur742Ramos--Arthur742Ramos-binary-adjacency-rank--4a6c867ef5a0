module
public import BinaryAdjacencyRank.GenericPacket
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact cardinality of the coordinate cube over an arbitrary finite set. -/
theorem finite_coordinate_cube_card {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (S : Finset A) :
    ((Finset.univ : Finset (I → A)).filter (fun f => ∀ i, f i ∈ S)).card = S.card ^ Fintype.card I := by
  classical
  let e : {f : I → A // ∀ i, f i ∈ S} ≃ (I → {a : A // a ∈ S}) := {
    toFun := fun f i => ⟨f.val i, f.property i⟩
    invFun := fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩
    left_inv := by intro f; rfl
    right_inv := by intro f; rfl }
  have hh := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_coe] at hh
  exact hh

/-- A uniform joint-atom bound gives a |S|^q bound for q target forms
landing in S; no independence between the target forms is assumed. -/
theorem finite_joint_target_set_bound {I Ω A : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype A] [DecidableEq A]
    (μ : Ω → ℝ) (f : Ω → I → A) (S : Finset A) (p : ℝ)
    (hbound : ∀ a : I → A, (∑ x : Ω, if ∀ i, f x i = a i then μ x else 0) ≤ p) :
    (∑ x : Ω, if ∀ i, f x i ∈ S then μ x else 0) ≤ (S.card : ℝ) ^ Fintype.card I * p := by
  classical
  let T := (Finset.univ : Finset (I → A)).filter (fun a => ∀ i, a i ∈ S)
  have hatom (a : I → A) : (∑ x : Ω, if f x = a then μ x else 0) ≤ p := by
    simpa only [funext_iff] using hbound a
  have hh := finite_image_event_mass_bound μ f T p hatom
  simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and,
    finite_coordinate_cube_card, Nat.cast_pow] using hh
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- Pointwise event inclusion preserves finite physical probability mass. -/
theorem finite_weighted_event_mass_mono {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (P Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x, P x → Q x) :
    (∑ x, if P x then μ x else 0) ≤ ∑ x, if Q x then μ x else 0 := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hP : P x
  · have hQ := hPQ x hP
    rw [if_pos hP, if_pos hQ]
  · rw [if_neg hP]
    split_ifs
    · exact hμ x
    · rfl
end BinaryAdjacencyRank
